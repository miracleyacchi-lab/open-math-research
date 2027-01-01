import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1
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
namespace Friedland.Binary.Ex8000
def P : Array Point := #[(885441,403959,794773),(933489,441002,42451),(271494,1012364,536111),(509533,424605,962839),(821873,870164,318047),(1014812,499749,375442),(611721,934974,952226),(229054,529203,146040),(295529,146535,792519),(99438,648407,838235),(262675,1035217,953939),(558434,1030526,739427),(849575,631141,945990),(154101,325214,103561),(765285,77325,942501),(891787,717210,346237),(495078,587008,105593),(370978,455263,331557),(640562,671533,957362),(214411,1013561,579364),(500182,464198,907344),(546679,273146,65305),(844133,963081,575353),(960490,14724,97803),(754666,880900,418197),(744755,864913,823183),(700610,655639,1199),(641621,517554,868288),(909748,349318,255760),(765753,341002,737823),(912756,66044,200349),(961565,595079,232474),(250207,842369,1014540),(149417,842195,569367),(469731,95647,84354),(1041469,335602,917596),(532615,1046450,978148),(513055,114356,316090),(578046,305231,740884),(130874,574034,348915),(854031,967049,566529),(213073,1010658,838261),(632486,573813,616162),(301631,466605,96084),(625253,836696,403599),(332448,603614,253868),(304433,192801,198592),(861371,195801,34575),(642540,1028968,688558),(272689,499679,72442),(94188,711694,794406),(136551,919361,156815),(968236,40519,883384),(84147,941803,733294),(967923,869648,566861),(716701,410304,878566),(739544,550056,289024),(547137,851055,246942),(890751,225655,938517),(712481,618452,865352),(995901,439798,607855),(288580,472450,516587),(692318,672344,1044653),(734240,961483,1030185),(831862,374728,86375),(340080,642550,120953),(510074,615593,660758),(351557,886129,199627),(254842,16997,767023),(284204,122825,739596),(231170,390134,833181),(178764,348690,446831),(855547,65214,105495),(821160,153468,896871),(731561,229401,47432),(856813,601743,665014),(954221,982013,560148),(631422,713650,77592),(27994,130489,665846),(197679,635792,870409),(603931,125510,410213),(95979,388120,874350),(1028147,121684,38160),(634918,22688,204044),(1007715,1017845,193958),(752997,129914,502513),(220806,762478,839644),(64053,982484,712348),(23890,570673,446294),(650747,106431,876508),(272546,73405,231557),(75468,678351,315686),(367310,457252,189078),(64008,528102,489823),(41292,625460,105824),(733294,1036240,410283),(209040,272770,375973),(948331,767137,493058),(879050,946135,963099),(597446,177655,731589),(705315,213296,1013500),(804624,60871,826958),(709049,165894,886492),(169822,358941,555194),(262865,122907,625782),(966178,463800,697939),(183312,13846,494536),(714375,429817,943822),(596758,917300,533306),(962081,326575,680457),(374501,407521,878352),(689561,263122,160865),(587832,724381,13041),(480200,777598,82915),(352235,774915,47917),(570761,294528,141388),(251795,799190,999429),(505233,369336,639774),(301862,706115,376650),(618952,992903,935271),(664533,895248,651247),(138774,750382,325371),(406866,784845,434549),(869168,682448,84645),(1599,623460,201652),(732518,350646,167856),(251046,233936,668362),(469904,397042,744856),(917948,706505,595750),(917020,434537,33078),(421808,914032,735922),(595038,438543,809696),(694363,743447,49053),(173723,466986,66990),(271820,735594,165347),(468048,553201,927933),(510936,952149,588676),(633317,792184,73)]
def ops : ℕ := 0xffffffffff8010002007000000800a0060047ffc01200e005002c02a00cfff8034022010007804802601400b006002e01900d006c03a01c00f008803e027011809004a02601000a805202101580b805002d01780b006003101900d4068033fff80e406c03801d80dc07403e01e80f007e0420208110080043023011c090049fff8114096050026012809c04d028814c0a404f02a81500ac05702c81680b005c02d81740bc061030017c0c406303201940cc06803381a40d406b03901b40d806ffff81c00e206e03981d80f207403a81dc0f407b03c01f810007d04181fc102082fff82100f80870428218110089045823011a08a0478238122090049025012609604c025c13209504d027013a09b04f828013c0a705182901420a805282a81520a605782b3ffe0a205702c415a0ab05802dc1660b805902d016a0ba05d82f01720bdfff830416c0be061030017e0c3062031818e0c9064032819a0cb066033818a0d006783441a40d406983541ac0df06d035c1b60dc06e83841b00d906f03981c60e007483a01cbfff07203a81c40ed07583b81e20e707783cc1e00ec07903dc1ea0f407c7ffc1f40f607c83ec1f80fd08003f81fe101081040c208105083842420c1080c886543201930ca065c32419a0cb066034019d0cd866433819e0d2069c34210a0d4068833e1a9fff868c34a1a60d506ac3581af0d706c435a1b00da86c83681b7fff86cc36c1b80dd86e43781be0dd06f437e1c00e187043841c60e4071038e1c50e487283961cc0e687383a01d10e787483ac1d90ea076c3aa1d70ec07683ba10efff87703a61df0f007843bc1e50f2078c3d01e60f5079c3d21e20f587b03da1ee0f7fffc3e01f10fa07d83e41f30fc87dc3ea1f80fd07f03fc1fb10007f44021ff101080c40820b102881c4102061048828418212106883c41c210108884c42810cfff885c43021510b086843221f10d8870442220111087443c224113888c452225fff88a044c22a11608b445e22b11708c446023511988d046c23211c88dc47023a11e08f447623e120890047e242121891048a246124092449424f123892c49c10b126094449a250fff895c4a425412989544ac25812d09644ba25b12e09784be2611317ffc4c626413309a04c026a13289a44d826713689c44d627313789c84dc27413b89d44f027613c89c04f427c13e8a084fe27b13f0a045002831438a1450810dfff8a2051628a1430a3051c2891468a3c52029114a0a4852a29314b0a6452e29bfff8a6053829a1900c8853a3211920c8c53c3261948c946503271950cbc6583301998cc465a32b1970cc866833719a8cd867433819d8ce467a33c19f0cfc53e10ffff8d006863411a20d146843491a30d3868e34b1a40d2869e34c1a68d406a23551a97ffc6a635c1aa0d606b23561ab8d6c6bc35d1b00d686be3611b18d886c83651b30da06ce36b1b48db06d436d1b78dc06dc3711b90dcc6e83751bd8dd8540110fff8de06ee37c1bc8de86fc3811c00e086fa37f1c38e0c70a3841c58e2070c3891c70e2bffe38c1c68e5472838f1c80e447263921cb0e5c73039b1cc8e6873a39e1ce0e8874a39f1d08e807483a61d38ea07463aa1d60eb47523ab1d78ec05461131d70ec7ffe3b31da8ec87683b71dc8ee87783b81db0eec77a3bf1e08f0077c3c21e27ffc7863c51e30f2478e3c81e58f2879a3ce1e60f407a23cf1e90f4c7a83d51eb8f707b03db1ec8f587b43dd1ef0f7c7c03e31f08f887d03e41f28f985421111f48fafffe3e71f60fb47d43ef1f80fb87e43f31f88fd87e83f51fd0ff07fa3f7fff8fe07f23fb1ff10108003ff201900880c401202902481040c207101c82040b206904881440f209904482c41520a105c83441820c906c83e41c210107454a11520f108c84bfff2109098844427214109085442c21490ac85a42e21790c4860435fff90cc9604b125b92c896c4b425992ec96a4b925c12e89784bd25f13049844c526392fc9804c3262132498c4ca26413389964cf26693309a04d126990dc54e11726bfffc9a84d526913589b44d826c93709b64dd26f93809bc4e1271139c9c84e3fff93a09ca4e627493ac9d84ea27693bc9dc4f327893c89ea4f427813d89f24f727c13e89fa4fb27e13f8a024ff2801410a065022839424a0c50528610e05501182847ffca145102869438a1650f2891444a3c51328b1450a3451728c1470a3251ffff9454a4051b28e9484a445252921498a4e52329414a4a5452d29614bca5653029894c8a6652e29a14d4a6c53829b94e4a7a53e29d14eca7854129f90e4552119fff9510a845452a0150ca8c5472a41528a9254b2a6154ca9a54e2a81544a9e552fff9550aac5552ac1564aae55a2ad957cab85602ae9578ac45652b0958cacc5672b415a4ac856a2b695acad85722b715bcae05742b895d4ae657b2bb10c8544112fff95e8af05772be15f8af25802c115f4b025832bf9610b0c5882c39614b1658afff9624b1a5912c79630b1c5902c91654b285972cb164cb3059b2cd1674b4059e2cf9670b325a12d21688b4a5a32d3169cb545a82d496b0b565ad2dd10ec55611b2d77ffcb605af2d896d4b665b42db16dcb645bb2de96e4b705bc2df1700b845bffff9704b8a5c32e39724c806423209720c966433249918b966443239928c8a64d3241930c9c64f32b9948ca065632a1944cb665332c1964caa65c2e510e855411afff9974cb466132f1990cc065f331198ccca66633399a0cd266a33599b4cd866e338fffcce067533799c8ce667633c19d0cee67933d99e8cfa67e33e19fcd046803409a0cd0a6863451a10d106873459a24d1a68e3479a30d226902e690f455a11dfff9a48d2669434b1a54d2e69834c9a6cd3469c34e9a78d426a23519a80d3e6a5fff9a90d4e6a83531aacd586aa3549ab4d5c6b13579ac8d666b435a9adcd706b035b1ae4d746bd35d9af8d7e6c33629b04d806c635e1b08d886c72e610f055811c3641b27ffe6ca3669b2cd986d13679b54da66d43671b48da06d636b9b60db26da36dfffcdb86dd36f1b7cdc26e33711b80dc86e53731ba0dd26e73761ba8dd66ed3771bbcde46f43781bccde26f637b9bf0df06f937a9becdf46fe2e790fc55e11f37e9c04e046fffff9c00e087053839c0ce1470c3849c34e1070e3831c2ce2070ffff9c48e2a71138b1c64e2671738a1c68e3872038c1c6ce3a71e38f9c8ce427223931c90e4e72b3929ca0e5472c3949cb4e5e72e3991cc0e687352e710f855c11e3989ccce6dfff39b9ce0e7273b39d1cf0e7c73f39e9d00e867423a29d04e88746fff9d1ce907493a51d34ea474e3a59d44e9874f3aa9d40eae7533ad1d60eb87593ae9d6cebe7d23af1f44fa07d73ea9f4cfac7d43ec9f60fb67602e811005601203ed1f70fc67dd3ef9f7bffe7e03f09f94fcc7e73f11fa0fc87ec3f49fbcfdc7eafff9facfda7f03f89fc8fe67f63fc1fe8fea7f73fe9fe4ff67f43fe1ffd008801403a001004803402a0190107fe405a03501481140620390127612e89104562121408203fffe817409204d02881540b206103281b40d207503881f411208103c824410fffd04e82a414a08d04c828412a0b505682e41620cd05e830418a0c906c83441aa0dd07083941d20ed07e83c421210507a84042221150867622e91108564122fffa0f90988494232135096847424213d09c85042921290a285342aa1590a885742c7ffd0b885942d21750b685e42fa1810c4863430a1910ca867434a1990d086a43721ad0da86c437a1c10e287243a21d50e687743b21e10f47632e9910c566123fffa1f10f687e44021e50fe87d441221110a881441a22110c8874452239118889445fffd11a88f448a24d12089444aa24912e89944d226113c89b44b22751388a3450229113e8a145122951508a7455a2a51548af45322b115c7652ea911456a125fffa2c11668ad458a2d11648b545d22d916e8b945c22ed17a8bc460a2f917e8c0fffa3091868c4464231918a8c746523251968cd467233d1a08d146a23491988d346aa3611b28d746d236d1b88d646ea37d1bc8e0470a3951d07672eb911c56e127fffa38d1c48e7475a3b51d28ea47623c11de8ee478a3c92c496547aa5812c89664b1fffd2d296b4b0a59d2d096a4b625bd2dc96d4b8a5c92e69704bb25dd2e89794baa5f52f897b4bc26052f497e4c026153049834c326111e87642ea11105681244c47ffd2fe98a4c4a62d30e98c4c726453209924c6a65132a98f4c9a65d3309994cb266933699d4ce267bffe9a14cfa6813469a44d1269534e9a84d4a6993569ac4d826a935a9ae4d7a6c93629b34daa6d136e9b84dca6e91cc7562e310d854c116fffa6f536c9bb4dfa6f93789c04e0a7193889c24e2a70d3969c84e3a73139a9c94e77ffd3949d14e8275139e9d24e9a7553b09d64ed276d3b29de4eea75d3ca9df4f0a7813b89e34f127993d29e44f5279d3d69ec4f427b51e67682ec1120570128fffa7c53e49f04f7a7b93f29f34fa27d93ee9f84faa7e93faa004fda8113f89fe4ffa80d403fff501281940aa08503a829412a0d506282d420a0e50ca83d422a135092859428a1850d2855436a1750e287d43aa2050f288d1ee76c2ee113057812cfffa889442a24512a8a544ca2751428ad454a2e517a8b145aa33518a8c1468a3251cfffd46ca3751aa8ed478a3851d28f547ea3e521290d482a44522a919492a47525a931480a48526a939494a4f52929514a0a53528a9591ec7662eb111856c126fffa9554b0a5952ba9714b6a5a53029754bca6152fa9894caa6353229a54cca67536a9afffea6e53629a94d0a7253829bd4e6a7153ba9d54eca7853ca9e94f8a7b53f29fd500a8153eaa0d508a825432a15510af0543aa311f076d2ee913457a12dfffaa355e2af257b2bdd5e6af457cabd55f0afa57f2bed5feafc57eac01602b02582ac0d60cb0afffac21616b04583ac25622b0c587ac7161cb0d5882c55624b1458c2c4d636b1758f2c5963ab1a58fac81632b215912a291f476a2ed112857412afffac8d648b26592ac9d650b295952cc1656b2c596acb965eb315992ccd66cb3459aace3ffeb3b59bace5678b3e59d2d0567ab3f5a02d15688b425a32d0d68eb485a4ad2969ab4b5a62d396a8b4f5a8ad4d6aeb525a82a3d1fe76f2ef913c57e12ffffad556acb585acad696b6b5f5ae2d756bcb605b0ad956c8b625b1ad9d6ccb685b4adb3ffeb6b5b52db56dcb6f5b82dc56e6b755b92dd16eeb795bd2dd96f0b7b5be2dfd6fab7e5c02e05704b835c22e19716b875c2aa452027712f09144582131fffae31710b8e5c4ae35714b925c7ae41722b945caae4d72cb9c5cbae61734b9bfffae7d732b9d5d12e79740ba15d1ae95748ba65d52ea174eba95d5aeb5758baf5d82ecd764bb65d72ec5768bb75daaee9770bb95dfaa492047722f111485841325de7ffd77abbb5df2f01782bc25e22f1578cbc95e1af2d79cbc85e3af29798bcdfffaf417a2bcf5e92f517a6bd95eb2f5d7aabda5ef2f617babdf5ee2f6d7c0be15f22f957c6bee5f12f997cebe85f4afa97d6bec5f6aa391f876e2ef113857c12e5f7fffd7e0bf15f92fd17eabf65f9afdd7f0bfa5fcafed7f8bfe5ffb001802bfd6017ffd80ac08601b01d812c0b6033029818c15606b03981ec106093045828c16609b05d830c1a60eb079838c226413085900c8460faa4d1fa7732f1914c586133611fffd902c83643321d90ac88644b231914c8b646b23991ec956483245924c94fffb24d92cc9864bb26593ac9a64e326d93eca464f3285940ca2651b29594eca665432a9956ca9657b2b9960cac656b2c5964cb4612aa552067752f2915458a135659b2dd973fff65ab2d9974cbd65c32ed982cbc65f32fd984cc0662b31d986cc8fffb31198ccc9665b33199ecca667335599acd266b33419a6cd766a33699a2cdb66e33619b2cdd66fb3799c4ce1670338d9ccce46102a412007702f01140580130482fffd9d0ce7672b3ad9dacee674b3a99decf2679b3b19eccf167bb3c19eacf4fffa3f99f2cfe67c33e99facfc67db4099fed01682340da00d056833421a0ed09687b439a16d106863445a1ad0a68a3449a26d156122a512087742f2115058813468c345fffed1a68b3465a38d1d68db48da3ed1e6913481a42d26692b4a1a48d27694fffda56d2e69634a9a5ad2f69934c1a68d33698b4d5a6cd3869bb4e9a72d3b69e3501a7ad4369f3505a7ed426a2b519a88d47613aa5d20e7772f3915c58e1376a47ffda92d4c6a53535a96d4f6a83539aa2d526a9b559aaad546acb55dab4d58fffb579ab8d5d6b2357dab6d636b2b581ac2d626b335a9ad6d676b435a5adcd6c6b6b5bdae0d716b935d1ae6d756bb35ddaf0d7c6142a612107782f411605901386bd35e7ffed7d6c13601af6d7e6bfb60db0ad816c33611b0ed886c4b62db14d8d6c83631b1dfff6c9b65db1ed966cd3645b2ad996c93675b40d986cdb671b3cd9f6d0b689b50da36d2369db4adaa6d6b6b1b5eda6614aa652127792f49164592139fffb6b9b60db16d936d1b72db86d9b6d5c22db7708384dc2ae14709385dc2ce1b70c3869c3ffff70eb865c42e2070e3891c3ce22711b89dc4ce287153895c60e2c71738bdc56e2d714b8d1c62e3571bb8c9c6cdbb615aa6d21677b2f5916c59613b71d7ffdc76e39719b8f9c70e3c72038fdc82e3d7223909c86e46724b915c90e47fffb929c9ce4c726b92dca2e54728393dca4e55729b959caee5872d3975cbce5c72db985cc0e5f731b965cc4e647333995cd2db66132a5920c7762f3115858c136fffb9adccee6a73639a1cdce6d739b9bdce0e7173939d5ce8e7673e39f9ceee78fffb9e9cf2e7d73dba01d02e7f7413a0dd08e85743ba19d10e897453a2dd18e8d748ba39d20e8f7493a51d26e9874aba65d2cdc06182a812207802f811805a0140fffba79d2ee9a74eba7dd40e9b74e3a85d44ea47533aa1d4aea7754bab1d56ea3fffbab9d54ead7583ac5d64eb5759babdd6ceb475bbae9d70ebb75cbaf1d7aebe7603afdd84ec3760bb11d8aec7764bb29d8cdba6152a6921477a2f5116859413a7647ffdd96ecf766bb39da0ecc768bb49da6ed776b3b51daaed876dbb75db8eda770bb79db3fff7703b7ddc6ee47733b95dd0ee2774bb9ddd4eee775bbb1ddaeef779bbc1de4ef177a3bd5decef777cbbf9df6dbd616aa7521a77d2f6917459a13d77d3be3ffef0877fbc05e04efc77ebc0de08f00782bc19e14f09785bc1de18f0dfffbc41e1ef0e789bc55e2cf12788bc71e28f1878cbc69e2ef1e78ebc6de3ef227903c95e4cf21791bca1e4ef2b794bca9e58dbe6172a7921c77e2f7117859c13e796bcbbffef30798bce1e6af2f79b3ccde68f3279bbce9e7cf3c79ebcfde86f417a03d11e8cf427a4fffde8afa07a3bd21e94fa27d0be8df48fa67d2be9df54fa97d6beadf58fae7d43ec5f5efb47db3ec1e72da960caa251f27692ec91245721297dabeddf64fb8fffbee9f78fbb7d9bee5f7cfc27e0bef5f80fbf7e23f0df8efca7e2bf19f91fff7e6bf2df98fc97e73f3dfa2fd07eb3f49fa6fd57ebbf51fb0fd97ed3f81fb6fdc7efbf75fc4fde7f23f8de9adc1618aa852227812f891845a2141fffbf85fccfe57f43fa5fcefeb7f53fb1fdafee7f8bfc1fdeff87f93fcdfe8ff57fbfffdff4ff97fb3ff5ff6fff7fe4001ffd004801400600b008803c01a00700a806c02e01900e807c026021014809404dea4dc26192a892247822f911885a414280afffe03101180b405e03301e80fc06e03501c8104076043022812408e04b026815c09e053fff81440b606102a81740b205f03481940c606703581cc0de07103681dc0f607503c81f40fe08704a820c101ea2dc3619aa8d2267832f9918c5a6143fffc10a089045823411e09104e825c12609f04c826c15e0a5053828415a0a9058fffc1560a305982d416e0bb05e82e417e0c1061831418e0c9067832c1aa0cd068834c1ae0d906d83741c60e7076837c1d1e96dc461a2a912287842fa11905a8144fffc1c20eb07783cc1ca0f507883dc1f20ff07d83f420a101088842420e103085846421a115fff845c23a10f089846c23e123092848425212f09584b424e13109a84e426e13d099850428613b09f8524295eaedc761baa9d22e7872fb919c5ae147853c29a155fff85642a215f0ab854c2b61650ae858c2c21670b585b42de1770b8fffc2e61830bc85d42fa1850c085fc30e1890bd86343161910c9866432a19d0cf863c3461a10d286ac35a1a70d786cc351ea0dc661b2a9922c7862fb11985ac146fffc36219b0db86d44c21bb0e1870438e263134899438a26f13389ac4f227113bfffc4da27513989f44f62811418a1450e27f1468a3c5122911458a7452e29314d8a6452a29f1508a8c54e2a51548acc395ea6dc561aaa9522a7852fa91945aa145fffc55a2ab1578ac456a2b71678ae45762bd15f8b045a22c71618b4c58a2cb16afffc59a2db16b8b845ba2e51648b645d62df1738b8c5de2e917c8bb45ea2f71788bec5e62ff17e8c0460e3091818c2c399ea8dcc61e2ab123878c2fe11b05b814c8c1461a30f189fffc6223151918c5c63232518e8c8463e32718d8ca465a32b1978cc4667fff19a8cdc67233b19e8d0c67e3411a28d246963471a68d3c6a23531ab8d546b63591b08d746ce36f1b18d94391eacdc861c2aa12307882fc11a05b0148fffc6be36b1b88dcc6d236d1ba8e0c6fa3771bd8dfc6f23811c38e2470a38b1c78e34723fff1ca8e5c73239b1d08e4c74639d1cf8e9474e3a91d78eac75a3b71d88ee47663bd1df8ed478a3c31e38eec39dec8dd46222ad124879430211d05c815486f47963c1fff8f2479a3d31ec8f3c7aa3d71e88f6c7ba3df1f08f947ce3e91f787647d63f31f8fffc7c63ed1fc8fd47ee3ff1fd8ff4802405201902481640f206904c82240720d90548324172119074371e98dbc6162a7121877c2f6117059813c907fffe42121290a484e42d21590bc86643521890dc87643921f90f4882443223912fffe44522a912489e44d229915c8b645122e91848ce459231917c8da46523a91a48de46b23891cc8f647723c91fc3a5eb2dc961caaa52327892fc91a45b2149fffc90247d242923c90e48d241925492649b248925c93a49f250926494a4a325392a7ffe4ab25792c49664ad25d92d49724bf26192f49824c726293249964d1269933499e4db26a9614b025832c4935c3a1eaadcb61daaad23678b2fd91ac5b614bfffcb165872c79654b1a5972c99644b3259d2d19694b3e5a12d496acb365af2d396c4b6a5b7fff96b4b765c32dc96fcb665bd2e09714b8e5d32e49754b9a5cb2e7978cba25d72ec976cbba5e72ef93843b9eb6dce61f2ab923c78e2ff11b85bc14efffcbca5e92f597bcbc25ed2fb97c4be65f52fd97e4c0a6032ff9804bfa60b3039824c1a6133079867ffe6113119854c2e61d30d9884c4a61f31398b4c5262f31998c4c5663531b98fcc8e63931d92dc32de76dab60daa2d1f676b2ed912c57612b9904c7bfff324990cc8a64d325993ccaa6573299964ca265d32d997ccc2663335fffccce66533499b4cde67133999d4cf267733d99f4d1e68333f9a14d126813439a4cd166953489a34d2e69b34c93943a9eb0dca61d2aa923478a2fd11a85b414afffc9ba69d34f9a9cd466a93529a84d5a6ab3589ae4d666b735a9aecd7a6af360fffc9ce6bf3639b2cd9a6c33629b24db26cf3689b54da66d736d9b74dbe6e13739b8cdd26e537a9bb4dd66ef37c93643adeb8dcd61eaab523a78d2fe91b45ba14d9bccde26f7fff9c04df66fd37f9c14e0670d3839c24e167173879c4ce2a71f388fffce3671d3939c84e467193969c94e5272f3959cc4e6673539b9ce4e7a73b3a09d0ce8e74b3a49cfce9a7453a7938c3bdeb4dcf61faabd23e78f2ff91bc5be14f9d44eaa759fff9d5cec27533ae9d8ceb67673af9d94ede76d3b59da4ee67713bc9df7ffe7753bb9dfcf0a77b3c19e2cf1278d3c79e04f0e7933cb9e64f427953c89e6cf3a7a33cf9e94f567ad3d993b43d1ecedd7623aadd24e79730391dc5ce157fffcf4e7b13da9edcf5e7b93dd9efcf7a7c33e39f04fae7c53e59f24f9a7d33e7fffcfb67d13ea9f64fba7df3f29facfc67e13f69f9cfe27ef3f49fd4ff27f73fe9fecfe6803400a0150128a340593a43d5ecadd5622aad524a79530291d45ca155fffd1568ad450a29d14a8b5454a2bd1628b345ba2e51768bf45ea30d1828c5464fffd18e8cb469a35519a8cf46ca36d1a28dd470a39d1ae8df472a3a51c68eb477a3cd1e28ed47ba3f51f28f540393bc3e5ebadd9624aae525279930491e45d2159a3ffffe8fb482a40d216901484a41d22290d487a44d22a91d48ba46523e923490a46fffe925494a49d25a92f498a50525693349aa4dd27693d4a4a4e527e9434a3a51529a94b4a8a53d2a695940893ac3b5ed0dd86242ae125079830411e05d0158fffd2aa9574ada5752ce96b4b2a57d2c29694b6a5cd2e296f4b1a5d52f297d4bfa5dfffe97b4c0a60d30e9894c5a63530a9954c8a65d31e99b4c9a68533e9994cea68d34a9ad4d4a6d53569a740693dc3dded2dda6252ae925479a30511e85d415afffd35e9b14dda6cd3729b74e0a71537a9bf4e3a70d3929cd4e5a7453aa9cf4edfffd3ba9d34eca75d3be9e34f0a79d3d29e54f6a7ad3de9f54f9a7c53ee9fb4fca7f540ea014ffa82540aa0340993c43d9ebcdd66232ad924c79630311d85cc156fffc9e680f505a835422a13507a85542ea1b50ca87543ea21511a895462a2b51393d502ffff51ba8a545aa35517a8cd47aa3b51ca905492a47521a93547ea45527a955496a51529a9654b6a5740a93e43fdeccddf627aafd25e79f30791fc5de15fa9754cffff52f93f54dea61532a9ad4e2a6d531a9e54e6a6953ba9d5502a7f53dfffca12a7d547aa25506a87542aa2d52aa8d548aa4d52eaa154eaa7d532aab54daa9554eaa9557aab5566ab141594443e9edaddd626aaf525a79d30691f45da15da0a7ffeab755aaaed582ab955eab0d57ead3562ab2d59eac7566ab555b2ad7568fffd05aadb56fab855baae3573ab955d6aed578abdd5d2aef57aabcd5f6af957eac1d5feb01582ac0d612b0f40c942c3e1ed8ddc6262af125879c30611f05d815cfffd616b0d590ac4562ab23594ac4d64ab2f599ac9d786bc15e2af1d796bc95e7af47ffebcd5e9af557aebd95edaf757cabe15efaf8d7cebe95f6afad7e6bf15f7afdd7eabf9601b0157f6b2d41793ec3f1edede862c2b212707a830c12205f0168fffbde2bfd603affd802c09605b03d836c15609b03583ac1760fb065822c21611fffd84ec256157a75852c2f619b0d585ac3961bb0c587ac3b621b115882c4d61fb11d896c49627b1458a6b2b40d944c3f9ed4dde6272af925c79e30711f85dc15efffd676c5562cb1858bac5b62fb1958c6c67634b15d8dec6b639b1ed8dac77638fffd66ac7963ab1f5902c8763fb20d912c85645b23592ac8f648b25d956c9364db265946c9d656b28593eb3740e94343eded6ddb625aaed25679b30591ec5d615bfffd94acb1654b2bd94ecb365eb2d596ecb965db2fd982cc9661b32d98acc766ab33d99acd166bfffd9a6cdd66fb3659b6ce7672b3859d2ce3678b3ad9deced67bb3cd9eacfb67cb3fda02b173ff937c37de9edbf617aa7d21e77f2f7917c59e13fb3f5a07fff682b41da12d11687b435a16d1368bb455a52d19690b46da3ed23692fffda3ad27695b4c5a5ed3369ab4b5a72d3b69bb4f5a7ed416a1b525a96d456a9b51da9ad516aab55dabeb31419943c3f5edcde06282b012607a030812005e0160fffda9ed596adb585acad696aeb5adac6d676bbb5c5adad6f6bab5edafad816b9fffdaf2d856bfb61db12d836c6b64db16d916c7b65db32d9b6cab675b3eda36d2b685b52dad6d3b6adb62b3d4189474401ee2de1628ab052627a130892045e2161945d672daffffb6d5b66db76deb6edb82dbf6dcb70db8adc76e5b725b9adcf6e89457ffedd36edad2dbaadd96ebb77dbc2ddd6f3b795bc6deb6f7b7c5bdadf36fbb7d5bfedf96fdb7f5c02b4941a9464405ee0de26292b092647a230912085e4162fffc40a51b701b835c0ae07707b825c26e15705b895c32e1170db85dc3ae1f710fffc42251f715b88dc5ae2f719b89dc52e31770b8e5c76e45771bb95dceee971abbadddaef1779bbd5c7ab5141c948c435efaded62eab3527a7ad30e92345fa16dad5ddf2eef77bfffddfeefb77ebc15e02f03783bc25e16f13786bc3de22f1b78aad75e2ffff78cbc7de3af27790bcade46f29792bcbde66f35796bcc5e6ef3979dbd05e8af437a4bd1dc6eb4f421949440dee4de3629ab0d2667a3309920c5e6163ac65e7bfff5adbd35e7ef517a5bd4de9ef577aabd65ec2f5b7afbd95ec6f677b4bd7569bfff7b5ac6dedaf6f7b8bdcdeeaf777bdbde5f06f7d7bfbe05f0af877c4be3df22f977c6be2dc9ab5941e94ac415eeade562aab1526a7a530a92145ea165be55f33fff7cfbe75f26f9b7d0be95f4efa37d5bea5f5efad7d8bed5f76fb97e0fffdf7efb37e4bf0df7afc57dbbf3df8efd17e5bf75f9afd77eabf65fa6fdf7edbf9dfc6fe17f2bfadc92b5541d9484419ee6de662b2b1926c7a630b12185ec166ad4fffee43720bfbdfd2fed7f9bfddfe2fff7fdc005ff2ffd7fac01601300d80afffd6bee51725c00e01f017803c04e02300b80cc06e03b02180fc08e053025815c0be04f031816c0cdcaeb6341b94a4411ee8de462a2b112687a430a12105e8164a10607303bfffc0fe06f035821c0f6083045823c12609704d82ac14609f05382bc167ffe84582dc1860c706582ec19e0d705f836c1be0e307383ac1de0d307b840c1f60ff08383cc235c8eb6141f949c429ef4dea62d2b292747aa30d12285f416afffdcd6e73843c22e10b089848c25e11f09584cc24e14b09d84fc28615309b855fffdcd2e6d851c29e15f0b1859c2d61730ad85bc2ee1930bd85fc30e18b0c1863c3561970cd867c375cdeb6942594b442deecdeb62dab2d2767ab30d922c5f616bfffc28aaa3868c35e1b30d386fc36e1cf0e5874c3be1d70e387ac3b61ef0f9879fffd6cf0fb881c3c620b0ff0a3c3f622310b880c43621f11788ac46624711388ec46e23f129892c4b5ce2b7142394dc439ef6dee62f2b3927c7ae30f12385fc16efffe243127897c4e627f14389dc4f62831458a6c53e29314b8a3c5462ab1538b0fffe2c71678b2c5a625716b8b7c5c62ef2018c6c80e4132078b6c84e423205907c83642b20b90dc5edceeb6b42694c4425ef2de962cab252727a930c92245f2169b96ffff21990fc85e43b221911c8b645322b91ac8be46323391dc8de47b23991ffffe48724572cc92e48f249920c9464a725592cc95e4b725f930c9764c724d912c9964db26b933c5cdceab6542494d4471f18dfc6362b712987bc316127061817cfffe317269937c55e4e7275938c9e5cfb27f940ca0e4f7287946ca164fb28f944b9e7fff28b948c56e32b29394aca5e53329d94dca965472a9959ca865572af953cab656b2b7958c625cf6b7542994cc431ef8dec62e2b312787ac30e12305f816ca07fffee3f727c5665732bb95ecafe5872c1966cb165972c9967cb465ab2d396cba050a32dbfffba265af2dd8aecb7e5c32e5973cb8e5d32eb976cbc65eb2fd97bcbce6032f997dc615ca6b3f41294143c9ebedd26212ac924479230111c85c4152fffe263303982ba1660f2ff987cc2662731198ccc3662b31f985cc76637321991fffdd27325993ccae267329998ccb665f33399cccee67b3359a2ccde68f3419a4cd0e69b3539a7c64dd22b7342c94ec475f1adfd636ab7529a7bd316927461a17dfffe31f3519aacd5e6b335b9afcd8e6cb34b9aecd866e336f9b9cda66d736d9bacddffff1979bdce166f337f9bece0e7133939c0ce1e7233979cace6673739d9cfce967473a79d5c665d2ab7742a94e443defedef62fab3d27e7af30f923c5fe16fc5d675f179fffc5f67533ad9ddce867633b59d9cf0677b3bf9e4cf167733c39e3c66e33b3cbfffcf567a33cd870cf3e7b73d39ebcf8e7bb3d99f9cf9e7c33e99f2cfae7df3ed9fbc5fdcaab4141094043c1ec0dd06202ac124079030011c05c0150fffe7173f143ccfd68034039fccfee81740d9fed046813525a07d04ea9b415a0efffd0af419a0bd06e847433a10d0e684b38da0fd0d6883447a91d49e86f521a94d4b6a5752fa2ec6c5d72b9943d957c47df1edff637ab7d29e7bf317927c61e17ffffe3231a1a13d4cea63535a9ed4dea7353faa4d4eeaa354faa9d566a97555ab8fffe3471a5aadd576acb43bab0d57eaaf563ab9d59eaef57dabad66eaff56daa2d5e6af7585a2cc69dd0eb7f42d94fc441efcdf06302b412807b03101240600170d60e8bffff2acc766b03587ac5d626b1f58daccd656b3b59fad0d696b575b5ad3fffe36b5ada30d6beb5248bad1d6f6b635b3adbd706b875c5ae3d726ba35cbae9d7370835d5a31c6a5d76b9d43e9574479f1cdfe6372b7929c7be317127861c17eb985ccbfffa0293febb7467ae7d75e8b75d9af4d776bbf5ebaf6d8070db86baf7baf4a7ae9dfffd196be343fa34d796be75f5b02d7febf35f7afee2e6c0f603c22d8370d35fba35c605cbab43411940c3c5ec2dd1620aac524279130091c45c2151fffbe02b6d8d9d846c27615b0dd87e8db619b0bd886c4b623b14e25ecc786fb0eae07fff46ef62d89e36f62bb17d8eec5b639b1ad90ec7b641b1fd916ca7647b26e11f0e3661a39c6e5d2eb7b430950c445f02df1630ab452827b13109244602171ba0dd37fffa15d926c97431b27d946887655b33d976ccb669b36e137093843b35ba7fffee8ba38d206caf43db37d9c6ceb679c29e1cece767fc5de2f70eb895c25ee2712367da58c6f5d42b8342f9504449f04df26312b492847b23111248604172fffe896545b3bcffecf76898cfda46d1f697b45da36d27699c49e1e776b899c4d956ffff1c3a3cda168ef695b4eda96d3769fc28e1eed47bb1c4eef6f187b8bc2ceecf1c36ada42c705d32b79431951c44df06df3631ab4d2867b3311924c606173d20e9134afb59da9ed436b1b5bdae7fff8bfb5de28718b8c9dc8e6078abbd9deefffe9176b5a47dafe88b6c1b61db16db36dbc3be3071cb90dc4fef9777bb95c27f0a73076e3a54c76dd8ab9b4429594489f24e026392b892a47c23191288624182fffe26b1ddb6edaf70fb87fb6fe206dc38cbc71e3477c38ebddce39f71bc03e00fffedcb6e78c1dba626f6f1b79dbaf18f909cc4e33f81bc2bc53ef7f76fb8fc2bf01f1db6efa55c78dd86b9f43f958c485f22e01638ab852a27c13189284622181ae97fff701c89dc0ee0b90bb95e446ddb95bcace57785b95fe04f14780bc57e29fffee1b71b5a2dc26e5f707c52e28f19b90fcc3e3a785fc31e05ef8f777b93c2af16f2cb753a5bc785d7eba14409584481f20e006382b812a07c03181280620180dc4685b70ffffc41ee5b713b94e2a6e6b8f3c98e4df8bbc33e2cf1ef94bca3e3edb2637f717a59dd471dffffb98dd5f363961c9cf2078c3c35e08efa7783b99cecf29f40373ba14c425bd2ac93d492242d1e48d9460229d11c87542e210d0548114fffd0cae7fa3adbd6e6748dc7be45723b917db8e46f6dbb6bdb4ed9f6cbb63db0fffd0bae8da48d2d724370bbbde4cf2c79abe54f1e78bfc37e07ef9f77fb97ce9edbf3f7755a68c77dd82ba944195a4491f28e0463a2b912a87c431a1290628184c71690f919cc2ffff31b98ba56e3c6def991e3ff287963cabe68f33f99bccbe64c797fff8f5a5fde86893967cc7e6a73a39f9e56f2178c7c39e09efaf787b9bdb9f34f4e3779a6bc6edd46b8b433952c455f0adf5632ab5528a7b5312925460a175fffee32e5f5c2dd66e6f739c7ce4d72d393fcdce6df32b9b3d14e6bf35ba23d10ae8ffff741731db2f4ef743bb0e65f3af9b5cc9e5af277925c7ee35715b885c2ef2cf44f75da69c735d4ab7d4359534459f0cdf66332b5928c7b6313125860c176fffed9ab87a4adb3eeb7715b8edb1eecb763b9edd7eed777dbb7ddfef477cbbe4fffd71b4bbbc0de46ed3745b93dbf6daf6afb43d97ec6f60faf3d6feb2f56faa3f2273b77a5a5ec79dd8eba7443959c48df26e03639ab8d2a67c3319928c626183fffe9739ddceaddb73779e18e3e78f3bfc3be94f21f95fd23e6df47fa3bd1be8cfffe39796da6ade9f3339e5cfee6f744bcd7e5af2378cbc3de0aefb778bb9ddbaf4af4eb7cda60c7a5d96bab44495ac495f2ae0563aab952aa7c531a929462a185d147fff47ba6edcff27b74fcb8e47f3ffa03d02e95f4aba53d28e93f49ba4bd24d137fff4c5bbad1f74f3789d16e81f3d39c1ccee5df283927c7fe35f15f887c2ff4874bb7cfa6dc725d52b894349524451f08df46322b512887b43121250608174bb26f17777fffe53f29b783ca4e51f28b943cbae6ff4fb9c7d64eb1f58bac3d60fffdd4f7adbe8dd9f4e7a5bd17e8273db9c5cd0e5e72a3929c80e367163889c30f49759b785a4bc7b5d9abad44695b4499f2ce0663b2b992ac7c631b129862c186a22ffff4cba4cdb56e8f9f1cb7e67f9abd2de6cf53fa9bc83ea4f51fa8bd43ea0fffd0db455a6cde37473a89bd4f4c74c3ce1e5cf2478d3c41e0cefc7793ba1dbcf54f5b37d5a64c7c5da2bb144895c44a1f30e0863c2ba12b07c831c12a0630188fffef57a31d19decf47ba2be84e82f9bbd03e80f3ff9fbcfbe7cf3df9ebcf3e78df4f3dfa0dfffde1f46ba67ea5f4bf4f7cdfe5bf23f8cfc3fe0befbf78fb9fdbbf4175977afa4dc61dcceb47413941c3cdec6dd3621aacd24679330191cc5c6153dbfee4b4dffffdc7ef3b793bf0df7efbb7dbbecdf5effb7fbbfcdfdefeb7f3bf8d287fff7e5bdcde66ee3749b90dbe6da36a9b40d966c63609af0d6e6b23569aa0f567423809a74c745d56b914389544461f10df86342b612907b83141260610178fffdd6344fba6ded746fa41ec0f55faabd7bea8f5dfaebd73eb8f5bfadbd6beb4fffdd5b4e3bcadfff59fa83eadf49fa17ce3e5df22f8d7c43e0defcf797ba3dbdf5ff47f7b7a29c7addaebb744b95dc4adf36e0b63dabad2b67cb31d92ac63618bfffe93ba59d3fe8574cbd33ed4f5e7b4bda3ed0f67fb3bd9beccf65fb2bd93ec8ffff393a19a49e9a75a7d7deaef4d7a1bce5e5ef24f8dbc45e0eefd779bba5dbef6b750b803a72c7e5db2bb944c95e44b1f38e0c63e2bb12b87cc31e12b063818cfffd63b15fd48ea3f51b78fd58e79f55baabd54ea9f54baa3d50ea7f53ba9bd4cfffef631abd6aac7f50fa5fd1de83f3d79c3ccde5cf297923c7de34f157883c2df41f55f805a70c7bdd9ebaf44795bc49df2ee0763bab9d2ae7c731b929c62e187fffe99b4a3a8cd30e9cf4eba88d43ea1b50ba84d41ea0b503a80d3fe9fb4fba7cfffe9db4c7a53d1fe8af42fa03cf7e76f38f9b3ccfe62f2ef963ca7e4ef24f913f25756b7bba89c7cdda6bb344995cc4a5f32e0963caba52b27c931c92a4632189fffe35b7e3d84e85f60ba13d80ebff5fbafbd7cebdf5ebaf3d78ebbf5dbaebd74c7df003fffd68eae7503a6bd21e86f3e79cbcd1e5ef2a792bc81e36f16788bc31f60f60f7efa67c6bdd1eb6f42794bc41deeede762bab1d26e7a730b921c5ee167defef7bfffbf4df9efdb80bc18e0bf05b82bc14e09f04b823c10e07f03b81bc0cffff00f7ebbe1de6eee774bb91dbeeda76abb41d96ec6760baf1d6eeb2756baa1f69f5af835a8ac7d5daabb544a95d44a9f34e0a63d2ba92b47ca31d12a863418affff577addd70eb7fb0be23f10f87fc3be1bf0cf85fc2be13f08f83fc1be0bf04ffff517b03d31eacfb57d8beb1f4efa27cebe61f26f8e7c4be11efef7a7babdc1f8af5b7833a8dc7eddb6bbb44d95ec4b5f3ae0d63eabb52ba7cd31e92b463a18ddf1ffffe03be0d27fbfbdfbefcf7dfbebdf3ef8f7bfbdbdebef4f79fbcbde3ef0e0e7fffe29a52df17b63d89eb0f4e7a23ce9e60f2678e3c49e10efe77a3ba9dc0f8075c7811a78c755d6ab9543a9554469f14dfa6352b692947ba315126861417ad45ffffe7bf3ce0dfc4be73f38f9bfcdbe6bf34f99fccbe63f30f97fcbbe5bf2cfffe9ebe2df02e037b6bd8deb2f4f7a2bcede62f2778ebc4de12eff77abbaddc2f9d761783ba8ec7f5dbabbd44e95f44b9f3ce0e63f2bb92bc7ce31f12b863c18effff02ba93d98eadf65bb2bd94ec9f64bb23d90ec7f63bb1bd8cec5f62bb13d88e0f7fffb0dd72eaf752ba6dd22e8773eb9cdcd2e5f72ab92dc82e37716b88dc32f6cf667813a79c74dd66b93439954c465f12df9634ab652927b93149264612179ffff6bbb5bdaced5f6abb53da8ed3f69bb4bda4ed1f68bb43da0ecff67bb3bd9cffff66bb0fd73eaff52fa6fd23e87f3ef9cfcd3e5ff2af92fc83e37f16f88fc33f9f76bf83fa8fc7fddbebbf44f95fc4bdf3ee0f63fabbd2be7cf31f92bc63e18fde7fbbbddbeecffffbabdd3ee8f73fb9bdcbee4f71fb8bdc3ee0f6ffb7bdbbedcf9dffffe27effde5fb5fd87eaff4dfa1fce7e5ff25f8dfc47e0fefdf79fba7dbff75f65f80fa77c73dd5eb8f437953c45df0edf7633ab5d28e7b7313925c60e177ffffcabe53f28f93fc9be4bf24f91fc8be43f20f8ffc7be3bf1cf8dfc6be33f18f9fffffe2ff03f77fb6fd8feb3f4ffa2fcefe63f27f8efc4fe13efff7afbafdc3f95f66f817a7bc75dd6eb9743b955c46df16dfb635ab6d2967bb315926c61617b
open Friedland.Binary.PivotSteps
def mask := geometric 8000 8280
def z0 : State := (groupRows 8000 60 (row 20 20 20 P) 138 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 8000 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 8000 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 8000 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 8000 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 8000 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 8000 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 8000 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 8000 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 8000 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 8000 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 8000 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 8000 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 8000 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 8000 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 8000 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 8000 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 8000 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 8000 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 8000 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 8000 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 8000 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 8000 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 8000 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 8000 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 8000 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 8000 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 8000 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 8000 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 8000 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 8000 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 8000 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 8000 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 8000 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 8000 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 8000 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 8000 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 8000 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 8000 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 8000 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 8000 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 8000 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 8000 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 8000 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 8000 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 8000 mask 11 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 8000 mask 11 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 8000 mask 11 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 8000 mask 11 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 8000 mask 11 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 8000 mask 11 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 8000 mask 11 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 8000 mask 11 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 8000 mask 12 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 8000 mask 12 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 8000 mask 12 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 8000 mask 12 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 8000 mask 12 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 8000 mask 12 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 8000 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 8000 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 8000 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 8000 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 8000 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 8000 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 8000 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 8000 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 8000 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 8000 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 8000 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 8000 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 8000 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 8000 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 8000 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 8000 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 8000 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 8000 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 8000 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 8000 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 8000 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 8000 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 8000 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 8000 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 8000 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 8000 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 8000 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 8000 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 8000 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 8000 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 8000 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 8000 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 8000 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 8000 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 8000 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 8000 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 8000 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 8000 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 8000 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 8000 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 8000 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 8000 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 8000 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 8000 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 8000 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 8000 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 8000 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 8000 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 8000 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 8000 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 8000 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 8000 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 8000 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 8000 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 8000 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 8000 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 8000 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 8000 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 8000 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 8000 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 8000 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 8000 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 8000 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 8000 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 8000 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 8000 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 8000 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 8000 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 8000 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 8000 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 8000 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 8000 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 8000 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 8000 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 8000 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 8000 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 8000 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 8000 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 8000 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 8000 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 8000 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 8000 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 8000 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 8000 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 8000 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 8000 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 8000 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 8000 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 8000 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 8000 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 8000 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 8000 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 8000 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 8000 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 8000 mask 12 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 8000 mask 12 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 8000 mask 13 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 8000 mask 13 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 8000 mask 13 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 8000 mask 13 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 8000 mask 13 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 8000 mask 13 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 8000 mask 13 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 8000 mask 13 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 8000 mask 13 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 8000 mask 13 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 8000 mask 13 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 8000 mask 13 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 8000 mask 13 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 8000 mask 13 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 8000 mask 13 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 8000 mask 13 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 8000 mask 13 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 8000 mask 13 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 8000 mask 13 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 8000 mask 13 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 8000 mask 13 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 8000 mask 13 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 8000 mask 13 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 8000 mask 13 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 8000 mask 13 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 8000 mask 13 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 8000 mask 13 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 8000 mask 13 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 8000 mask 13 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 8000 mask 13 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 8000 mask 13 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 8000 mask 13 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 8000 mask 13 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 8000 mask 13 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 8000 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 8000 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 8000 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 8000 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 8000 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 8000 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 8000 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 8000 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 8000 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 8000 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 8000 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 8000 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 8000 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 8000 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 8000 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 8000 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 8000 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 8000 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 8000 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 8000 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 8000 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 8000 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 8000 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 8000 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 8000 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 8000 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 8000 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 8000 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 8000 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 8000 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 8000 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 8000 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 8000 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 8000 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 8000 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 8000 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 8000 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 8000 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 8000 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 8000 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 8000 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 8000 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 8000 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 8000 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 8000 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 8000 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 8000 mask 13 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 8000 mask 13 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 8000 mask 14 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 8000 mask 14 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 8000 mask 14 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 8000 mask 14 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 8000 mask 14 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 8000 mask 14 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 8000 mask 14 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 8000 mask 14 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 8000 mask 14 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 8000 mask 14 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 8000 mask 14 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 8000 mask 14 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 8000 mask 14 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 8000 mask 14 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 8000 mask 14 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 8000 mask 14 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 8000 mask 14 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 8000 mask 14 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 8000 mask 14 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 8000 mask 14 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 8000 mask 14 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 8000 mask 14 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 8000 mask 14 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 8000 mask 14 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 8000 mask 14 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 8000 mask 14 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 8000 mask 14 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 8000 mask 14 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 8000 mask 14 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 8000 mask 14 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 8000 mask 14 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 8000 mask 14 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 8000 mask 14 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 8000 mask 14 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 8000 mask 14 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 8000 mask 14 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 8000 mask 14 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 8000 mask 14 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 8000 mask 14 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 8000 mask 14 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 8000 mask 14 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 8000 mask 14 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 8000 mask 14 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 8000 mask 14 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 8000 mask 14 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 8000 mask 14 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 8000 mask 14 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 8000 mask 14 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 8000 mask 14 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 8000 mask 14 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 8000 mask 14 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 8000 mask 14 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 8000 mask 14 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 8000 mask 14 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 8000 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 8000 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 8000 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 8000 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 8000 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 8000 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 8000 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 8000 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 8000 mask 14 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 8000 mask 14 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 8000 mask 15 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 8000 mask 15 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 8000 mask 15 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 8000 mask 15 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 8000 mask 15 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 8000 mask 15 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 8000 mask 15 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 8000 mask 15 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 8000 mask 15 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 8000 mask 15 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 8000 mask 15 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 8000 mask 15 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 8000 mask 15 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 8000 mask 15 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 8000 mask 15 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 8000 mask 15 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 8000 mask 15 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 8000 mask 15 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 8000 mask 15 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 8000 mask 15 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 8000 mask 15 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 8000 mask 15 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 8000 mask 15 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 8000 mask 15 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 8000 mask 15 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 8000 mask 15 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 8000 mask 15 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 8000 mask 15 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 8000 mask 15 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 8000 mask 15 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 8000 mask 15 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 8000 mask 15 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 8000 mask 15 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 8000 mask 15 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 8000 mask 15 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 8000 mask 15 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 8000 mask 15 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 8000 mask 15 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 8000 mask 15 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 8000 mask 15 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 8000 mask 15 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 8000 mask 15 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 8000 mask 15 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 8000 mask 15 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 8000 mask 15 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 8000 mask 15 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 8000 mask 15 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 8000 mask 15 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 8000 mask 15 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 8000 mask 15 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 8000 mask 15 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 8000 mask 15 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 8000 mask 15 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 8000 mask 15 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 8000 mask 16 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 8000 mask 16 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 8000 mask 16 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 8000 mask 16 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 8000 mask 16 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 8000 mask 16 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 8000 mask 16 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 8000 mask 16 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 8000 mask 16 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 8000 mask 16 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 8000 mask 16 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 8000 mask 16 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 8000 mask 16 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 8000 mask 16 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 8000 mask 16 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 8000 mask 16 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 8000 mask 16 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 8000 mask 16 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 8000 mask 16 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 8000 mask 16 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 8000 mask 16 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 8000 mask 16 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 8000 mask 16 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 8000 mask 16 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 8000 mask 16 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 8000 mask 16 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 8000 mask 16 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 8000 mask 16 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 8000 mask 16 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 8000 mask 16 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 8000 mask 16 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 8000 mask 16 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 8000 mask 16 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 8000 mask 16 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 8000 mask 16 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 8000 mask 16 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 8000 mask 16 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 8000 mask 16 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 8000 mask 16 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 8000 mask 16 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 8000 mask 16 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 8000 mask 16 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 8000 mask 16 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 8000 mask 16 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 8000 mask 17 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 8000 mask 17 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 8000 mask 17 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 8000 mask 17 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 8000 mask 17 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 8000 mask 17 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 8000 mask 17 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 8000 mask 17 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 8000 mask 17 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 8000 mask 17 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 8000 mask 17 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 8000 mask 17 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 8000 mask 17 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 8000 mask 17 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 8000 mask 17 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 8000 mask 17 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 8000 mask 17 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 8000 mask 17 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 8000 mask 17 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 8000 mask 17 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 8000 mask 17 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 8000 mask 17 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 8000 mask 17 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 8000 mask 17 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 8000 mask 17 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 8000 mask 17 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 8000 mask 17 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 8000 mask 17 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 8000 mask 17 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 8000 mask 17 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 8000 mask 17 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 8000 mask 17 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 8000 mask 17 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 8000 mask 17 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 8000 mask 17 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 8000 mask 17 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 8000 mask 17 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 8000 mask 17 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 8000 mask 18 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 8000 mask 18 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 8000 mask 18 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 8000 mask 18 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 8000 mask 18 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 8000 mask 18 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 8000 mask 18 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 8000 mask 18 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 8000 mask 18 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 8000 mask 18 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 8000 mask 18 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 8000 mask 18 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 8000 mask 18 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 8000 mask 18 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 8000 mask 18 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 8000 mask 18 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 8000 mask 18 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 8000 mask 18 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 8000 mask 18 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 8000 mask 18 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 8000 mask 18 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 8000 mask 18 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 8000 mask 18 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 8000 mask 18 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 8000 mask 18 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 8000 mask 18 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 8000 mask 18 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 8000 mask 18 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 8000 mask 18 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 8000 mask 18 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 8000 mask 19 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 8000 mask 19 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 8000 mask 19 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 8000 mask 19 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 8000 mask 19 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 8000 mask 19 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 8000 mask 19 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 8000 mask 19 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 8000 mask 19 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 8000 mask 19 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 8000 mask 19 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 8000 mask 19 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 8000 mask 19 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 8000 mask 19 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 8000 mask 19 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 8000 mask 19 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 8000 mask 19 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 8000 mask 19 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 8000 mask 19 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 8000 mask 19 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 8000 mask 19 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 8000 mask 19 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 8000 mask 19 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 8000 mask 19 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 8000 mask 19 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 8000 mask 19 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 8000 mask 19 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 8000 mask 19 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 8000 mask 20 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 8000 mask 20 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 8000 mask 20 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 8000 mask 20 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 8000 mask 20 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 8000 mask 20 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 8000 mask 20 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 8000 mask 20 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 8000 mask 20 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 8000 mask 20 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 8000 mask 20 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 8000 mask 20 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 8000 mask 20 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 8000 mask 20 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 8000 mask 20 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 8000 mask 20 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 8000 mask 20 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 8000 mask 20 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 8000 mask 20 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 8000 mask 20 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 8000 mask 20 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 8000 mask 20 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 8000 mask 21 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 8000 mask 21 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 8000 mask 21 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 8000 mask 21 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 8000 mask 21 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 8000 mask 21 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 8000 mask 21 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 8000 mask 21 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 8000 mask 21 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 8000 mask 21 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 8000 mask 21 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 8000 mask 21 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 8000 mask 21 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 8000 mask 21 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 8000 mask 21 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 8000 mask 21 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 8000 mask 21 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 8000 mask 21 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 8000 mask 21 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 8000 mask 21 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 8000 mask 22 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 8000 mask 22 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 8000 mask 22 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 8000 mask 22 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 8000 mask 22 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 8000 mask 22 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 8000 mask 22 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 8000 mask 22 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 8000 mask 22 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 8000 mask 22 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 8000 mask 22 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 8000 mask 22 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 8000 mask 22 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 8000 mask 22 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 8000 mask 22 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 8000 mask 22 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 8000 mask 22 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 8000 mask 22 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 8000 mask 23 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 8000 mask 23 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 8000 mask 23 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 8000 mask 23 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 8000 mask 23 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 8000 mask 23 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 8000 mask 23 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 8000 mask 23 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 8000 mask 23 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 8000 mask 23 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 8000 mask 23 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 8000 mask 23 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 8000 mask 23 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 8000 mask 23 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 8000 mask 24 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 8000 mask 24 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 8000 mask 24 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 8000 mask 24 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 8000 mask 24 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 8000 mask 24 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 8000 mask 24 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 8000 mask 24 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 8000 mask 24 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 8000 mask 24 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 8000 mask 24 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 8000 mask 24 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 8000 mask 24 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 8000 mask 24 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 8000 mask 25 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 8000 mask 25 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 8000 mask 25 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 8000 mask 25 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 8000 mask 25 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 8000 mask 25 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 8000 mask 25 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 8000 mask 25 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 8000 mask 25 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 8000 mask 25 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 8000 mask 25 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 8000 mask 25 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 8000 mask 26 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 8000 mask 26 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 8000 mask 26 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 8000 mask 26 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 8000 mask 26 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 8000 mask 26 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 8000 mask 26 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 8000 mask 26 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 8000 mask 26 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 8000 mask 26 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 8000 mask 27 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 8000 mask 27 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 8000 mask 27 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 8000 mask 27 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 8000 mask 27 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 8000 mask 27 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 8000 mask 27 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 8000 mask 27 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 8000 mask 27 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 8000 mask 27 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 8000 mask 28 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 8000 mask 28 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 8000 mask 28 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 8000 mask 28 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 8000 mask 28 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 8000 mask 28 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 8000 mask 28 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 8000 mask 28 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 8000 mask 29 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 8000 mask 29 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 8000 mask 29 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 8000 mask 29 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 8000 mask 29 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 8000 mask 29 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 8000 mask 29 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 8000 mask 29 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 8000 mask 30 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 8000 mask 30 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 8000 mask 30 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 8000 mask 30 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 8000 mask 30 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 8000 mask 30 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 8000 mask 31 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 8000 mask 31 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 8000 mask 31 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 8000 mask 31 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 8000 mask 31 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 8000 mask 31 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 8000 mask 31 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 8000 mask 31 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 8000 mask 32 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 8000 mask 32 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 8000 mask 32 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 8000 mask 32 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 8000 mask 33 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 8000 mask 33 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 8000 mask 33 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 8000 mask 33 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 8000 mask 33 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 8000 mask 33 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 8000 mask 34 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 8000 mask 34 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 8000 mask 34 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 8000 mask 34 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 8000 mask 35 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 8000 mask 35 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 8000 mask 35 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 8000 mask 35 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 8000 mask 35 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 8000 mask 35 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 8000 mask 36 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 8000 mask 36 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 8000 mask 36 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 8000 mask 36 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 8000 mask 37 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 8000 mask 37 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 8000 mask 38 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 8000 mask 38 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 8000 mask 38 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 8000 mask 38 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 8000 mask 39 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 8000 mask 39 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 8000 mask 39 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 8000 mask 39 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 8000 mask 40 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 8000 mask 40 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 8000 mask 41 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 8000 mask 41 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 8000 mask 41 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 8000 mask 41 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 8000 mask 42 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 8000 mask 42 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 8000 mask 43 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 8000 mask 43 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 8000 mask 44 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 8000 mask 44 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 8000 mask 45 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 8000 mask 45 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 8000 mask 46 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 8000 mask 46 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 8000 mask 47 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 8000 mask 47 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 8000 mask 48 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 8000 mask 48 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 8000 mask 49 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 8000 mask 49 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 8000 mask 50 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 8000 mask 50 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 8000 mask 52 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 8000 mask 52 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 8000 mask 53 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 8000 mask 53 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 8000 mask 55 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 8000 mask 55 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 8000 mask 57 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 8000 mask 57 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 8000 mask 59 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 8000 mask 59 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 8000 mask 61 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 8000 mask 61 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 8000 mask 64 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 8000 mask 64 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 8000 mask 66 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 8000 mask 66 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 8000 mask 70 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 8000 mask 70 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 8000 mask 73 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 8000 mask 73 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 8000 mask 78 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 8000 mask 78 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 8000 mask 83 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 8000 mask 83 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 8000 mask 90 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 8000 mask 90 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 8000 mask 98 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 8000 mask 98 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 8000 mask 109 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 8000 mask 109 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 8000 mask 125 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 8000 mask 125 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 8000 mask 149 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 8000 mask 149 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 8000 mask 194 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 8000 mask 194 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 8000 mask 298 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 8000 mask 298 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 8000 mask 1 z370 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 20 20 20 138 P 8279 ops=true :=
  PivotSteps.verify_of_pass 20 20 20 138 P 8279 ops (by decide) (by decide)
    (PivotSteps.append 8000 mask 11 8268 z0 z1 step0 (PivotSteps.append 8000 mask 11 8257 z1 z2 step1 (PivotSteps.append 8000 mask 11 8246 z2 z3 step2 (PivotSteps.append 8000 mask 11 8235 z3 z4 step3 (PivotSteps.append 8000 mask 11 8224 z4 z5 step4 (PivotSteps.append 8000 mask 11 8213 z5 z6 step5 (PivotSteps.append 8000 mask 11 8202 z6 z7 step6 (PivotSteps.append 8000 mask 11 8191 z7 z8 step7 (PivotSteps.append 8000 mask 11 8180 z8 z9 step8 (PivotSteps.append 8000 mask 11 8169 z9 z10 step9 (PivotSteps.append 8000 mask 11 8158 z10 z11 step10 (PivotSteps.append 8000 mask 11 8147 z11 z12 step11 (PivotSteps.append 8000 mask 11 8136 z12 z13 step12 (PivotSteps.append 8000 mask 11 8125 z13 z14 step13 (PivotSteps.append 8000 mask 11 8114 z14 z15 step14 (PivotSteps.append 8000 mask 11 8103 z15 z16 step15 (PivotSteps.append 8000 mask 11 8092 z16 z17 step16 (PivotSteps.append 8000 mask 11 8081 z17 z18 step17 (PivotSteps.append 8000 mask 11 8070 z18 z19 step18 (PivotSteps.append 8000 mask 11 8059 z19 z20 step19 (PivotSteps.append 8000 mask 11 8048 z20 z21 step20 (PivotSteps.append 8000 mask 11 8037 z21 z22 step21 (PivotSteps.append 8000 mask 11 8026 z22 z23 step22 (PivotSteps.append 8000 mask 11 8015 z23 z24 step23 (PivotSteps.append 8000 mask 11 8004 z24 z25 step24 (PivotSteps.append 8000 mask 11 7993 z25 z26 step25 (PivotSteps.append 8000 mask 12 7981 z26 z27 step26 (PivotSteps.append 8000 mask 12 7969 z27 z28 step27 (PivotSteps.append 8000 mask 12 7957 z28 z29 step28 (PivotSteps.append 8000 mask 12 7945 z29 z30 step29 (PivotSteps.append 8000 mask 12 7933 z30 z31 step30 (PivotSteps.append 8000 mask 12 7921 z31 z32 step31 (PivotSteps.append 8000 mask 12 7909 z32 z33 step32 (PivotSteps.append 8000 mask 12 7897 z33 z34 step33 (PivotSteps.append 8000 mask 12 7885 z34 z35 step34 (PivotSteps.append 8000 mask 12 7873 z35 z36 step35 (PivotSteps.append 8000 mask 12 7861 z36 z37 step36 (PivotSteps.append 8000 mask 12 7849 z37 z38 step37 (PivotSteps.append 8000 mask 12 7837 z38 z39 step38 (PivotSteps.append 8000 mask 12 7825 z39 z40 step39 (PivotSteps.append 8000 mask 12 7813 z40 z41 step40 (PivotSteps.append 8000 mask 12 7801 z41 z42 step41 (PivotSteps.append 8000 mask 12 7789 z42 z43 step42 (PivotSteps.append 8000 mask 12 7777 z43 z44 step43 (PivotSteps.append 8000 mask 12 7765 z44 z45 step44 (PivotSteps.append 8000 mask 12 7753 z45 z46 step45 (PivotSteps.append 8000 mask 12 7741 z46 z47 step46 (PivotSteps.append 8000 mask 12 7729 z47 z48 step47 (PivotSteps.append 8000 mask 12 7717 z48 z49 step48 (PivotSteps.append 8000 mask 12 7705 z49 z50 step49 (PivotSteps.append 8000 mask 12 7693 z50 z51 step50 (PivotSteps.append 8000 mask 12 7681 z51 z52 step51 (PivotSteps.append 8000 mask 12 7669 z52 z53 step52 (PivotSteps.append 8000 mask 12 7657 z53 z54 step53 (PivotSteps.append 8000 mask 12 7645 z54 z55 step54 (PivotSteps.append 8000 mask 12 7633 z55 z56 step55 (PivotSteps.append 8000 mask 12 7621 z56 z57 step56 (PivotSteps.append 8000 mask 12 7609 z57 z58 step57 (PivotSteps.append 8000 mask 12 7597 z58 z59 step58 (PivotSteps.append 8000 mask 12 7585 z59 z60 step59 (PivotSteps.append 8000 mask 12 7573 z60 z61 step60 (PivotSteps.append 8000 mask 12 7561 z61 z62 step61 (PivotSteps.append 8000 mask 12 7549 z62 z63 step62 (PivotSteps.append 8000 mask 12 7537 z63 z64 step63 (PivotSteps.append 8000 mask 12 7525 z64 z65 step64 (PivotSteps.append 8000 mask 12 7513 z65 z66 step65 (PivotSteps.append 8000 mask 12 7501 z66 z67 step66 (PivotSteps.append 8000 mask 12 7489 z67 z68 step67 (PivotSteps.append 8000 mask 12 7477 z68 z69 step68 (PivotSteps.append 8000 mask 12 7465 z69 z70 step69 (PivotSteps.append 8000 mask 12 7453 z70 z71 step70 (PivotSteps.append 8000 mask 12 7441 z71 z72 step71 (PivotSteps.append 8000 mask 12 7429 z72 z73 step72 (PivotSteps.append 8000 mask 12 7417 z73 z74 step73 (PivotSteps.append 8000 mask 12 7405 z74 z75 step74 (PivotSteps.append 8000 mask 12 7393 z75 z76 step75 (PivotSteps.append 8000 mask 12 7381 z76 z77 step76 (PivotSteps.append 8000 mask 13 7368 z77 z78 step77 (PivotSteps.append 8000 mask 13 7355 z78 z79 step78 (PivotSteps.append 8000 mask 13 7342 z79 z80 step79 (PivotSteps.append 8000 mask 13 7329 z80 z81 step80 (PivotSteps.append 8000 mask 13 7316 z81 z82 step81 (PivotSteps.append 8000 mask 13 7303 z82 z83 step82 (PivotSteps.append 8000 mask 13 7290 z83 z84 step83 (PivotSteps.append 8000 mask 13 7277 z84 z85 step84 (PivotSteps.append 8000 mask 13 7264 z85 z86 step85 (PivotSteps.append 8000 mask 13 7251 z86 z87 step86 (PivotSteps.append 8000 mask 13 7238 z87 z88 step87 (PivotSteps.append 8000 mask 13 7225 z88 z89 step88 (PivotSteps.append 8000 mask 13 7212 z89 z90 step89 (PivotSteps.append 8000 mask 13 7199 z90 z91 step90 (PivotSteps.append 8000 mask 13 7186 z91 z92 step91 (PivotSteps.append 8000 mask 13 7173 z92 z93 step92 (PivotSteps.append 8000 mask 13 7160 z93 z94 step93 (PivotSteps.append 8000 mask 13 7147 z94 z95 step94 (PivotSteps.append 8000 mask 13 7134 z95 z96 step95 (PivotSteps.append 8000 mask 13 7121 z96 z97 step96 (PivotSteps.append 8000 mask 13 7108 z97 z98 step97 (PivotSteps.append 8000 mask 13 7095 z98 z99 step98 (PivotSteps.append 8000 mask 13 7082 z99 z100 step99 (PivotSteps.append 8000 mask 13 7069 z100 z101 step100 (PivotSteps.append 8000 mask 13 7056 z101 z102 step101 (PivotSteps.append 8000 mask 13 7043 z102 z103 step102 (PivotSteps.append 8000 mask 13 7030 z103 z104 step103 (PivotSteps.append 8000 mask 13 7017 z104 z105 step104 (PivotSteps.append 8000 mask 13 7004 z105 z106 step105 (PivotSteps.append 8000 mask 13 6991 z106 z107 step106 (PivotSteps.append 8000 mask 13 6978 z107 z108 step107 (PivotSteps.append 8000 mask 13 6965 z108 z109 step108 (PivotSteps.append 8000 mask 13 6952 z109 z110 step109 (PivotSteps.append 8000 mask 13 6939 z110 z111 step110 (PivotSteps.append 8000 mask 13 6926 z111 z112 step111 (PivotSteps.append 8000 mask 13 6913 z112 z113 step112 (PivotSteps.append 8000 mask 13 6900 z113 z114 step113 (PivotSteps.append 8000 mask 13 6887 z114 z115 step114 (PivotSteps.append 8000 mask 13 6874 z115 z116 step115 (PivotSteps.append 8000 mask 13 6861 z116 z117 step116 (PivotSteps.append 8000 mask 13 6848 z117 z118 step117 (PivotSteps.append 8000 mask 14 6834 z118 z119 step118 (PivotSteps.append 8000 mask 14 6820 z119 z120 step119 (PivotSteps.append 8000 mask 14 6806 z120 z121 step120 (PivotSteps.append 8000 mask 14 6792 z121 z122 step121 (PivotSteps.append 8000 mask 14 6778 z122 z123 step122 (PivotSteps.append 8000 mask 14 6764 z123 z124 step123 (PivotSteps.append 8000 mask 14 6750 z124 z125 step124 (PivotSteps.append 8000 mask 14 6736 z125 z126 step125 (PivotSteps.append 8000 mask 14 6722 z126 z127 step126 (PivotSteps.append 8000 mask 14 6708 z127 z128 step127 (PivotSteps.append 8000 mask 14 6694 z128 z129 step128 (PivotSteps.append 8000 mask 14 6680 z129 z130 step129 (PivotSteps.append 8000 mask 14 6666 z130 z131 step130 (PivotSteps.append 8000 mask 14 6652 z131 z132 step131 (PivotSteps.append 8000 mask 14 6638 z132 z133 step132 (PivotSteps.append 8000 mask 14 6624 z133 z134 step133 (PivotSteps.append 8000 mask 14 6610 z134 z135 step134 (PivotSteps.append 8000 mask 14 6596 z135 z136 step135 (PivotSteps.append 8000 mask 14 6582 z136 z137 step136 (PivotSteps.append 8000 mask 14 6568 z137 z138 step137 (PivotSteps.append 8000 mask 14 6554 z138 z139 step138 (PivotSteps.append 8000 mask 14 6540 z139 z140 step139 (PivotSteps.append 8000 mask 14 6526 z140 z141 step140 (PivotSteps.append 8000 mask 14 6512 z141 z142 step141 (PivotSteps.append 8000 mask 14 6498 z142 z143 step142 (PivotSteps.append 8000 mask 14 6484 z143 z144 step143 (PivotSteps.append 8000 mask 14 6470 z144 z145 step144 (PivotSteps.append 8000 mask 14 6456 z145 z146 step145 (PivotSteps.append 8000 mask 14 6442 z146 z147 step146 (PivotSteps.append 8000 mask 14 6428 z147 z148 step147 (PivotSteps.append 8000 mask 14 6414 z148 z149 step148 (PivotSteps.append 8000 mask 14 6400 z149 z150 step149 (PivotSteps.append 8000 mask 15 6385 z150 z151 step150 (PivotSteps.append 8000 mask 15 6370 z151 z152 step151 (PivotSteps.append 8000 mask 15 6355 z152 z153 step152 (PivotSteps.append 8000 mask 15 6340 z153 z154 step153 (PivotSteps.append 8000 mask 15 6325 z154 z155 step154 (PivotSteps.append 8000 mask 15 6310 z155 z156 step155 (PivotSteps.append 8000 mask 15 6295 z156 z157 step156 (PivotSteps.append 8000 mask 15 6280 z157 z158 step157 (PivotSteps.append 8000 mask 15 6265 z158 z159 step158 (PivotSteps.append 8000 mask 15 6250 z159 z160 step159 (PivotSteps.append 8000 mask 15 6235 z160 z161 step160 (PivotSteps.append 8000 mask 15 6220 z161 z162 step161 (PivotSteps.append 8000 mask 15 6205 z162 z163 step162 (PivotSteps.append 8000 mask 15 6190 z163 z164 step163 (PivotSteps.append 8000 mask 15 6175 z164 z165 step164 (PivotSteps.append 8000 mask 15 6160 z165 z166 step165 (PivotSteps.append 8000 mask 15 6145 z166 z167 step166 (PivotSteps.append 8000 mask 15 6130 z167 z168 step167 (PivotSteps.append 8000 mask 15 6115 z168 z169 step168 (PivotSteps.append 8000 mask 15 6100 z169 z170 step169 (PivotSteps.append 8000 mask 15 6085 z170 z171 step170 (PivotSteps.append 8000 mask 15 6070 z171 z172 step171 (PivotSteps.append 8000 mask 15 6055 z172 z173 step172 (PivotSteps.append 8000 mask 15 6040 z173 z174 step173 (PivotSteps.append 8000 mask 15 6025 z174 z175 step174 (PivotSteps.append 8000 mask 15 6010 z175 z176 step175 (PivotSteps.append 8000 mask 15 5995 z176 z177 step176 (PivotSteps.append 8000 mask 16 5979 z177 z178 step177 (PivotSteps.append 8000 mask 16 5963 z178 z179 step178 (PivotSteps.append 8000 mask 16 5947 z179 z180 step179 (PivotSteps.append 8000 mask 16 5931 z180 z181 step180 (PivotSteps.append 8000 mask 16 5915 z181 z182 step181 (PivotSteps.append 8000 mask 16 5899 z182 z183 step182 (PivotSteps.append 8000 mask 16 5883 z183 z184 step183 (PivotSteps.append 8000 mask 16 5867 z184 z185 step184 (PivotSteps.append 8000 mask 16 5851 z185 z186 step185 (PivotSteps.append 8000 mask 16 5835 z186 z187 step186 (PivotSteps.append 8000 mask 16 5819 z187 z188 step187 (PivotSteps.append 8000 mask 16 5803 z188 z189 step188 (PivotSteps.append 8000 mask 16 5787 z189 z190 step189 (PivotSteps.append 8000 mask 16 5771 z190 z191 step190 (PivotSteps.append 8000 mask 16 5755 z191 z192 step191 (PivotSteps.append 8000 mask 16 5739 z192 z193 step192 (PivotSteps.append 8000 mask 16 5723 z193 z194 step193 (PivotSteps.append 8000 mask 16 5707 z194 z195 step194 (PivotSteps.append 8000 mask 16 5691 z195 z196 step195 (PivotSteps.append 8000 mask 16 5675 z196 z197 step196 (PivotSteps.append 8000 mask 16 5659 z197 z198 step197 (PivotSteps.append 8000 mask 16 5643 z198 z199 step198 (PivotSteps.append 8000 mask 17 5626 z199 z200 step199 (PivotSteps.append 8000 mask 17 5609 z200 z201 step200 (PivotSteps.append 8000 mask 17 5592 z201 z202 step201 (PivotSteps.append 8000 mask 17 5575 z202 z203 step202 (PivotSteps.append 8000 mask 17 5558 z203 z204 step203 (PivotSteps.append 8000 mask 17 5541 z204 z205 step204 (PivotSteps.append 8000 mask 17 5524 z205 z206 step205 (PivotSteps.append 8000 mask 17 5507 z206 z207 step206 (PivotSteps.append 8000 mask 17 5490 z207 z208 step207 (PivotSteps.append 8000 mask 17 5473 z208 z209 step208 (PivotSteps.append 8000 mask 17 5456 z209 z210 step209 (PivotSteps.append 8000 mask 17 5439 z210 z211 step210 (PivotSteps.append 8000 mask 17 5422 z211 z212 step211 (PivotSteps.append 8000 mask 17 5405 z212 z213 step212 (PivotSteps.append 8000 mask 17 5388 z213 z214 step213 (PivotSteps.append 8000 mask 17 5371 z214 z215 step214 (PivotSteps.append 8000 mask 17 5354 z215 z216 step215 (PivotSteps.append 8000 mask 17 5337 z216 z217 step216 (PivotSteps.append 8000 mask 17 5320 z217 z218 step217 (PivotSteps.append 8000 mask 18 5302 z218 z219 step218 (PivotSteps.append 8000 mask 18 5284 z219 z220 step219 (PivotSteps.append 8000 mask 18 5266 z220 z221 step220 (PivotSteps.append 8000 mask 18 5248 z221 z222 step221 (PivotSteps.append 8000 mask 18 5230 z222 z223 step222 (PivotSteps.append 8000 mask 18 5212 z223 z224 step223 (PivotSteps.append 8000 mask 18 5194 z224 z225 step224 (PivotSteps.append 8000 mask 18 5176 z225 z226 step225 (PivotSteps.append 8000 mask 18 5158 z226 z227 step226 (PivotSteps.append 8000 mask 18 5140 z227 z228 step227 (PivotSteps.append 8000 mask 18 5122 z228 z229 step228 (PivotSteps.append 8000 mask 18 5104 z229 z230 step229 (PivotSteps.append 8000 mask 18 5086 z230 z231 step230 (PivotSteps.append 8000 mask 18 5068 z231 z232 step231 (PivotSteps.append 8000 mask 18 5050 z232 z233 step232 (PivotSteps.append 8000 mask 19 5031 z233 z234 step233 (PivotSteps.append 8000 mask 19 5012 z234 z235 step234 (PivotSteps.append 8000 mask 19 4993 z235 z236 step235 (PivotSteps.append 8000 mask 19 4974 z236 z237 step236 (PivotSteps.append 8000 mask 19 4955 z237 z238 step237 (PivotSteps.append 8000 mask 19 4936 z238 z239 step238 (PivotSteps.append 8000 mask 19 4917 z239 z240 step239 (PivotSteps.append 8000 mask 19 4898 z240 z241 step240 (PivotSteps.append 8000 mask 19 4879 z241 z242 step241 (PivotSteps.append 8000 mask 19 4860 z242 z243 step242 (PivotSteps.append 8000 mask 19 4841 z243 z244 step243 (PivotSteps.append 8000 mask 19 4822 z244 z245 step244 (PivotSteps.append 8000 mask 19 4803 z245 z246 step245 (PivotSteps.append 8000 mask 19 4784 z246 z247 step246 (PivotSteps.append 8000 mask 20 4764 z247 z248 step247 (PivotSteps.append 8000 mask 20 4744 z248 z249 step248 (PivotSteps.append 8000 mask 20 4724 z249 z250 step249 (PivotSteps.append 8000 mask 20 4704 z250 z251 step250 (PivotSteps.append 8000 mask 20 4684 z251 z252 step251 (PivotSteps.append 8000 mask 20 4664 z252 z253 step252 (PivotSteps.append 8000 mask 20 4644 z253 z254 step253 (PivotSteps.append 8000 mask 20 4624 z254 z255 step254 (PivotSteps.append 8000 mask 20 4604 z255 z256 step255 (PivotSteps.append 8000 mask 20 4584 z256 z257 step256 (PivotSteps.append 8000 mask 20 4564 z257 z258 step257 (PivotSteps.append 8000 mask 21 4543 z258 z259 step258 (PivotSteps.append 8000 mask 21 4522 z259 z260 step259 (PivotSteps.append 8000 mask 21 4501 z260 z261 step260 (PivotSteps.append 8000 mask 21 4480 z261 z262 step261 (PivotSteps.append 8000 mask 21 4459 z262 z263 step262 (PivotSteps.append 8000 mask 21 4438 z263 z264 step263 (PivotSteps.append 8000 mask 21 4417 z264 z265 step264 (PivotSteps.append 8000 mask 21 4396 z265 z266 step265 (PivotSteps.append 8000 mask 21 4375 z266 z267 step266 (PivotSteps.append 8000 mask 21 4354 z267 z268 step267 (PivotSteps.append 8000 mask 22 4332 z268 z269 step268 (PivotSteps.append 8000 mask 22 4310 z269 z270 step269 (PivotSteps.append 8000 mask 22 4288 z270 z271 step270 (PivotSteps.append 8000 mask 22 4266 z271 z272 step271 (PivotSteps.append 8000 mask 22 4244 z272 z273 step272 (PivotSteps.append 8000 mask 22 4222 z273 z274 step273 (PivotSteps.append 8000 mask 22 4200 z274 z275 step274 (PivotSteps.append 8000 mask 22 4178 z275 z276 step275 (PivotSteps.append 8000 mask 22 4156 z276 z277 step276 (PivotSteps.append 8000 mask 23 4133 z277 z278 step277 (PivotSteps.append 8000 mask 23 4110 z278 z279 step278 (PivotSteps.append 8000 mask 23 4087 z279 z280 step279 (PivotSteps.append 8000 mask 23 4064 z280 z281 step280 (PivotSteps.append 8000 mask 23 4041 z281 z282 step281 (PivotSteps.append 8000 mask 23 4018 z282 z283 step282 (PivotSteps.append 8000 mask 23 3995 z283 z284 step283 (PivotSteps.append 8000 mask 24 3971 z284 z285 step284 (PivotSteps.append 8000 mask 24 3947 z285 z286 step285 (PivotSteps.append 8000 mask 24 3923 z286 z287 step286 (PivotSteps.append 8000 mask 24 3899 z287 z288 step287 (PivotSteps.append 8000 mask 24 3875 z288 z289 step288 (PivotSteps.append 8000 mask 24 3851 z289 z290 step289 (PivotSteps.append 8000 mask 24 3827 z290 z291 step290 (PivotSteps.append 8000 mask 25 3802 z291 z292 step291 (PivotSteps.append 8000 mask 25 3777 z292 z293 step292 (PivotSteps.append 8000 mask 25 3752 z293 z294 step293 (PivotSteps.append 8000 mask 25 3727 z294 z295 step294 (PivotSteps.append 8000 mask 25 3702 z295 z296 step295 (PivotSteps.append 8000 mask 25 3677 z296 z297 step296 (PivotSteps.append 8000 mask 26 3651 z297 z298 step297 (PivotSteps.append 8000 mask 26 3625 z298 z299 step298 (PivotSteps.append 8000 mask 26 3599 z299 z300 step299 (PivotSteps.append 8000 mask 26 3573 z300 z301 step300 (PivotSteps.append 8000 mask 26 3547 z301 z302 step301 (PivotSteps.append 8000 mask 27 3520 z302 z303 step302 (PivotSteps.append 8000 mask 27 3493 z303 z304 step303 (PivotSteps.append 8000 mask 27 3466 z304 z305 step304 (PivotSteps.append 8000 mask 27 3439 z305 z306 step305 (PivotSteps.append 8000 mask 27 3412 z306 z307 step306 (PivotSteps.append 8000 mask 28 3384 z307 z308 step307 (PivotSteps.append 8000 mask 28 3356 z308 z309 step308 (PivotSteps.append 8000 mask 28 3328 z309 z310 step309 (PivotSteps.append 8000 mask 28 3300 z310 z311 step310 (PivotSteps.append 8000 mask 29 3271 z311 z312 step311 (PivotSteps.append 8000 mask 29 3242 z312 z313 step312 (PivotSteps.append 8000 mask 29 3213 z313 z314 step313 (PivotSteps.append 8000 mask 29 3184 z314 z315 step314 (PivotSteps.append 8000 mask 30 3154 z315 z316 step315 (PivotSteps.append 8000 mask 30 3124 z316 z317 step316 (PivotSteps.append 8000 mask 30 3094 z317 z318 step317 (PivotSteps.append 8000 mask 31 3063 z318 z319 step318 (PivotSteps.append 8000 mask 31 3032 z319 z320 step319 (PivotSteps.append 8000 mask 31 3001 z320 z321 step320 (PivotSteps.append 8000 mask 31 2970 z321 z322 step321 (PivotSteps.append 8000 mask 32 2938 z322 z323 step322 (PivotSteps.append 8000 mask 32 2906 z323 z324 step323 (PivotSteps.append 8000 mask 33 2873 z324 z325 step324 (PivotSteps.append 8000 mask 33 2840 z325 z326 step325 (PivotSteps.append 8000 mask 33 2807 z326 z327 step326 (PivotSteps.append 8000 mask 34 2773 z327 z328 step327 (PivotSteps.append 8000 mask 34 2739 z328 z329 step328 (PivotSteps.append 8000 mask 35 2704 z329 z330 step329 (PivotSteps.append 8000 mask 35 2669 z330 z331 step330 (PivotSteps.append 8000 mask 35 2634 z331 z332 step331 (PivotSteps.append 8000 mask 36 2598 z332 z333 step332 (PivotSteps.append 8000 mask 36 2562 z333 z334 step333 (PivotSteps.append 8000 mask 37 2525 z334 z335 step334 (PivotSteps.append 8000 mask 38 2487 z335 z336 step335 (PivotSteps.append 8000 mask 38 2449 z336 z337 step336 (PivotSteps.append 8000 mask 39 2410 z337 z338 step337 (PivotSteps.append 8000 mask 39 2371 z338 z339 step338 (PivotSteps.append 8000 mask 40 2331 z339 z340 step339 (PivotSteps.append 8000 mask 41 2290 z340 z341 step340 (PivotSteps.append 8000 mask 41 2249 z341 z342 step341 (PivotSteps.append 8000 mask 42 2207 z342 z343 step342 (PivotSteps.append 8000 mask 43 2164 z343 z344 step343 (PivotSteps.append 8000 mask 44 2120 z344 z345 step344 (PivotSteps.append 8000 mask 45 2075 z345 z346 step345 (PivotSteps.append 8000 mask 46 2029 z346 z347 step346 (PivotSteps.append 8000 mask 47 1982 z347 z348 step347 (PivotSteps.append 8000 mask 48 1934 z348 z349 step348 (PivotSteps.append 8000 mask 49 1885 z349 z350 step349 (PivotSteps.append 8000 mask 50 1835 z350 z351 step350 (PivotSteps.append 8000 mask 52 1783 z351 z352 step351 (PivotSteps.append 8000 mask 53 1730 z352 z353 step352 (PivotSteps.append 8000 mask 55 1675 z353 z354 step353 (PivotSteps.append 8000 mask 57 1618 z354 z355 step354 (PivotSteps.append 8000 mask 59 1559 z355 z356 step355 (PivotSteps.append 8000 mask 61 1498 z356 z357 step356 (PivotSteps.append 8000 mask 64 1434 z357 z358 step357 (PivotSteps.append 8000 mask 66 1368 z358 z359 step358 (PivotSteps.append 8000 mask 70 1298 z359 z360 step359 (PivotSteps.append 8000 mask 73 1225 z360 z361 step360 (PivotSteps.append 8000 mask 78 1147 z361 z362 step361 (PivotSteps.append 8000 mask 83 1064 z362 z363 step362 (PivotSteps.append 8000 mask 90 974 z363 z364 step363 (PivotSteps.append 8000 mask 98 876 z364 z365 step364 (PivotSteps.append 8000 mask 109 767 z365 z366 step365 (PivotSteps.append 8000 mask 125 642 z366 z367 step366 (PivotSteps.append 8000 mask 149 493 z367 z368 step367 (PivotSteps.append 8000 mask 194 299 z368 z369 step368 (PivotSteps.append 8000 mask 298 1 z369 z370 step369 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex8000

namespace Friedland.Binary.Ex6174
def P : Array Point := #[(13836,807918,1589546),(14586,882003,84902),(4243,2024727,1072221),(7962,849209,1925677),(12842,1740328,636093),(15857,999497,750884),(9559,1869948,1904451),(3579,1058406,292079),(4618,293069,1585037),(1554,1296814,1676469),(4105,2070433,1907877),(8726,2061051,1478854),(13275,1262281,1891980),(2408,650427,207122),(11958,154650,1885001),(13935,1434419,692474),(7736,1174015,211186),(5797,910525,663113),(10009,1343066,1914723),(3351,2027121,1158727),(7816,928396,1814687),(8542,546292,130610),(13190,1926161,1150706),(15008,29448,195606),(11792,1761799,836394),(11637,1729826,1646365),(10948,1311278,2397),(10026,1035108,1736575),(14215,698636,511519),(11965,682003,1475646),(14262,132088,400697),(15025,1190157,464947),(3910,1684737,2029079),(2335,1684390,1138733),(7340,191294,168708),(16273,671204,1835192),(8323,2092899,1956295),(8017,228711,632180),(9032,610462,1481767),(2045,1148067,697829),(13345,1934098,1133057),(3330,2021316,1676521),(9883,1147625,1232323),(4713,933210,192167),(9770,1673392,807197),(5195,1207228,507736),(4757,385601,397183),(13459,391601,69149),(10040,2057935,1377115),(4261,999358,144883),(1472,1423388,1588811),(2134,1838721,313630),(15129,81038,1766768),(1315,1883606,1466587),(15124,1739296,1133721),(11199,820608,1757131),(11556,1100112,578047),(8550,1702109,493883),(13918,451310,1877033),(11133,1236903,1730703),(15561,879595,1215709),(4510,944900,1033174),(10818,1344688,2089305),(11473,1922966,2060369),(12998,749455,172749),(5314,1285100,241906),(7970,1231185,1321515),(5494,1772257,399254),(3982,33993,1534045),(4441,245649,1479191),(3613,780267,1666362),(2794,697379,893662),(13368,130428,210990),(12831,306936,1793742),(11431,458802,94863),(13388,1203485,1330028),(14910,1964025,1120295),(9866,1427299,155183),(438,260978,1331692),(3089,1271584,1740817),(9437,251020,820426),(1500,776240,1748699),(16065,243367,76320),(9921,45376,408087),(15746,2035689,387915),(11766,259827,1005026),(3451,1524956,1679288),(1001,1964967,1424695),(374,1141345,892588),(10168,212862,1753015),(4259,146810,463113),(1180,1356702,631372),(5740,914503,378155),(1001,1056203,979646),(646,1250920,211648),(11458,2072480,820566),(3267,545539,751945),(14818,1534273,986115),(13736,1892270,1926197),(9336,355310,1463177),(11021,426592,2027000),(12573,121742,1653916),(11079,331788,1772984),(2654,717882,1110388),(4108,245814,1251563),(15097,927600,1395877),(2865,27691,989071),(11163,859634,1887643),(9325,1834599,1066612),(15033,653150,1360913),(5852,815042,1756703),(10775,526244,321730),(9185,1448761,26081),(7504,1555195,165830),(5504,1549830,95833)]
def ops : ℕ := 0x5ffffff8004000005003001000e003004002c01200c007002802000d0078044024014009806402ffff00a806003401600d807403801e012008004401f010808c04a0270137ffc05202a01400ac05802d01800b806603601780c406803501e80e406403801b80ec07404501f00fc0780400218110082042023012008e050025014c09204c0258137ffe04e02a013c0a205202c01540ac05702d01700ba05902dfffc0bc064030817c0c406303381800ca06603481a00d806b03701b40de07303881e80e007203501d00ee07903a81d80f007b03e01f410007e041020fffe08104201fc110085044821811c08d045021c11808b04782401220920498257ffe09604c025012e09904d027813609d04e028013e0a1051028c1500a5052029814e0ab05482a81580b005702b415e0b105982d416c0b2fff82f01680b705c82fc1700bd05f02e81800bb061031018a0c106183181900cc0638327ffe0ca06583341a00cf06903381a20d306c03581a80d506b83641b40db06e03781ba0df07003881c20e307203941cc0e907383a01d60ecfff83a81da0ee07983d01de0f007903c41ea0f907c03d81f60fd07b83e82000fc07f03ffffe101081041020c103082841c212108085842821810d087043c220115088844c22411a08a046422c11808b846c23811e08e848c24811ffff8480244121092849824e12809484a825612c09684c026412e09984d425e13b09a7ffc26c13809e84f026213a09f04fc2841410a0050c2881490a305142941480a7053028e1b90dd05483761bc0de86f83821c00df870c38a153fff871038c1c20e387203921cd0e5072c3a01d40e7073c3a21d50eb07303a41d30ec075fffe1d90ed87683b81dd0ef87803c21e20f2078c3cc1de0f287a43ce1ea0f587c43d01ec0f687b83e01f50fa07c83e61ef0fc87dc3f41500fb7ffc3f01fb0fe88003f81ff10087f8406204102880840c20d104081c41420b106084041220e107884c429fff108885442e21210b086043621910d087043a21f1108878440222111889044a22811388a845222e11308ac458139fff88bc46223011688d046a23211b08e046623c11c88dc47423b11e88fc47c2401218913ffe2421208918492247122892049824a12689384a024b12789444a625212a89504b625712b09644ba25812f097c4c025c12d09844c6151fff89984c426813489944c8270135899c4da26c13509c84dc27413789d44e627113b09dc4f027cfff89e44f427d13f0a044fe27b1400a0c5082821428a2c5102861438a2451828f1450a345262941470a4052429814b0a4452a14bfff8a5c53229b14e0a7453429e14f8a805422a31520a8854a2a61538aa055a2a91550aafffe2af1580ab055c2b81590ac45662b615a0ae456a2bc15d0adc5762be1600af45822bf1618b145842c61638b1059a2cf1648b28598155fff8b2c59c2d11698b485902d416a8b405ac2d716c0b645b82da16d8b745be2e016f0b845c5fff1748b945c62e61740b905d42e71758bb05da2ef1790bb85e22f317a0be05ee2f617a8bec5f22fc17d0bf85fa2ff1808c08608156fff8c0c6003071828c2461630a1878c306ec3771b90c386e83731ba8de06f43791bd8df06fc37d1bffffc7063801c08e147043871c20e1871a3881c58e2871e3891c70e307223931c80e507243951cd0e5c72c3981ce0e7461a154fff8e6c74239f1cc8e8073c3a21d20e9c75a3a31d58e947523aa1d40eb074c3b11d70ec8769fff1da8ed875e3b31d80edc7703b91dd0ef077a3c01dd8ef877e3c11e10f0c7883c81e28f187923c71e60f3479c3ca1e58f3c620157fff8f407a23d51e90f5c7a63d91eb0f687a83db1ee8f787c63d81ee0f947c43e11f30f7c7c1fff1f20fa07d43ec1f58fb87da3e71f78fcc7e03e91f88fc87ea3f61fc0fd07f23f71ff8fec7f83fd2000ff88024022018fe862615afff9010810409206101880a40b205101c81a40e208103c822412209905082a41620bfffc83041b20c906883c41c20f9074848421211908084442721410a484a42621590a885a42e21610c085e43121910cc86843921a90dc62815b21dfffc87a43621c10e887e43c21f11148844402209118886444223912089244a225fffc89844e22791408a245222991348a845622a91648ae45a22c11788b645d23011888c646122f91908b846523311a48ce46a23411b0622158235fffc8da46e23791c08e247223991d48ee47423b11e48f447e23c11ec8f847d23f9207ffe4802411214906484244121890e489246122c91e48e2469250920492245125492249324b125c93249824d126c93849f24e927862c15d2507ffc9444a1252929094c4a7254128c9544ac25692ac95e4ae25892c09644b4259fffc96c4b725c12d49724bd25d93009744bc26112f89864c6262132498a4ca267931ca5a4cd29714c0a5652f29914c4a58534299932062a15c29b14d4a73fff29d94dca7053a2a214f0a8053d2a294f8a8254229f950ca8e5462a47ffca9254a2a99538a9854b2a6953caa25502ab1548aa85552ab9568ab255d2b0156cab055c2af9584ac455e2b215acac65682b2932c624159ffffffcacc5672b515a4ad856f2b715b4aea5702b895ccae45762ba15dcaf257b2bc7fffffe57f2be95f0af457e2c09608b005832c21618b125882c29628b1c5872c6962cb1e58c2c81644b245942cc1654b265992cd133062e15e2cb165fffe5a12ce166cb3c59d2d1967cb485a02d11698b4a5aa2d396acb505a92d716b3ffe5af2d916c4b685ad2da96c0b725b72db16e0b665bc2dd96f4b7c5c02dd16fcb865c42e11714b8e5c92e31704b905cc2e593406321602e57ffcb9a5ce2e79740ba45d32e89750baa5d62ed1774bb05d72ee176cbbc5d92f0fffcbbe5e22f0178cbd05e42f297a4bcc5e72f597a8bd85ef2f717c0bda5f52f997c8be25f82fa17d8bee5fa2fc97ecbf85fe300133863c16530097f7ffe4d22ff9808c14603302181cc0a6083059818c1260e3079830c1a612308984c9ae610fff9854c2c61430d985cc4861830d1874c3261c3101878c3e6263119894c54621311189cc5062931598b0c5a62f3171350636162fff98c0c6263231998d0c6a63731b18e4c7063b31e98f0c7c63f31d1900c866423229904c88646fff9924c906473259928c9a650326193cca46593289958c9c65332a995cca865832f1968cb665c32e998ccbe6603309354638163332fffcccc66733519b0cde66433419b4cdc66933819c4cd667233999d4ce867633cfffccee67b33e19f4cfc68133f9a10d046803439a14d066e53441a18dc868b3739ba4dcc6e83759bb0ddc6ea3769bc4dde6f0344934463015ffff9bc8dec6f43799bd4dee6fa37c1be4df86fb37f1bf4e027023821c18dfe7053807ffce067073849c20e2070a3859c34e187123871c3ce287153889c58e307173899c64e3671c38f1c74e3471f3909c80e44723346936063e166fff9c98e4a7243939ca8e5872d3949cb8e5072b3979cc0e627383991cd4e6c73339a7ffce7873739c9cece7473d39f1d04e8474339f9d1ce8c7453a21d24e807483a51d30e9e74b3a69d38ea27503aa1d4cea4755345136c6441693adfffceac7573ac1d68ebc7593ae1d74ec075f3b19d84ec87623b41d98eca7673b49db4edc76afff9dacee07723b61dc4ede7753bb1dccee87773bc1decef277d3be1df8ef47803c09e20f087823bf9e18f0e78934813686421683c61e0fffe7853c69e28f207943c59e38f2278f3c99e48f327983ca9e5cf3679a3cb7ffcf3e7a23d09e70f3a7a03d29e78f467a43d39e98f507ad3d49eb0f547ab3d71ebcf607b13d99ee0f647b53dc9ed0f6c7b734913646401673dd9efbffe7bc3dd1ef4f7e7c03e09f0cf847c43e29f1cf8c7c83e51f2cf987ce3e49f3cfa07cd3e89f4bffe7d43e99f60fac7da3ee1f64faa7d73ed9f74fc27de3ef9f88fc07e33f31fa8fd07ec3f21fa4fce7e533c12fc60c14d3f69facfdc7effff9fc4fe87f33fc1fc8fe07f63fa9fecfee7fa3fc9ff8ff87ff3fea005000802fffa011006805403202901680e406201d01a814407a04502081840d204902a81340f205902e82140ea07d04081934c137c64c16dfffa089046824412a0a104c827414a0ad05482c41820b905a82f418a0d106e83641c20cbffe83541ca0e907683c41ea0f907e840421212908289d422210d14089e451a27d1428a2453229114a8a8454a2b114e846348937464816b4557ffd1568ae456a2bd1608b2459a2c51688b645c22d516e8bc45d22f517c8c045da2e51828bffffa3091888c3463a32118a8ca463233119a8cb464a3391a28d0467a34d1a48d546ea35d1ac8d846ca3511b484934a937064616afffa36d1b88df47023851c68e246f23951c88e8475239d1cc8e9475a3b11da8ee4787ffd1e28ef479a3d11ea8f247b23dd1f28fc47c23ed1fe8fa47f23f5204900480a40d20a9064822429210907485a43921a84d34c938064e16efffa425218912488245522290f489a45922891848d246d23291c48ea45d23c91f490a499240923fffa49124a92749124a525092e49524bd25692c498a4b526093449b24cd26a93749924e127693a49e24f527284c34a137864a16c42724fd281fff49f25052849434a2251528c9474a525212969494a625352a294e4a7fffd2a68504ac25492a895b4a825552ae9564aca5692b895d4b0a5792c095f4b1a5892c89654b3259d2d296a4b425b12d684b34b1394658173fffa5b52dc9784b825c52e49734b7a5d12f29754bda5d92fc97c4bba5e92fe9804c17ffd2fa9814c1a61530c9844c3a6293109894c5a6393189904c6a63d3249914ca266932c9954cc265d32699c4cea67d33284f3499388652170fffa66d3429a04d1268d34899e4d326953509a74d7a6b93589aa4d6a6a53629ab4d97ffd3669b54d826d136c9b84dd26dd3789b94dda6f537c9c14dfa7093869c64e0271138a9c74e427293929cb4e6273d39c85134d138465016f4eb27353a49d0fffa7453a69db4eea7553be9dc4eba7653b09e04ef27853b49e24f5a78d3cdfff4f2a7a13c89e74f827b93d29ef4f527b53e69f44f8a7c93ee9f94faa7e14069fc52b29693eca574fd29713fa85334b939865a174fffa7ed4b6a5852ea9654bca6052fa9894caa61532298d4d0a6753529a54cca6b53828154d9fff536a9b94e4a6f53aa9cd4e2a7653ca9dd4f0a7b53d29f14e8a8254029f5502a7e53faa0d508a875472a253fe85434d938c654171423aa15511fff5452a2d50ca8c546aa3d520a92548aa4d528a9754aaa6152caa154d2149532a9d54dfffd53eaa254e2a81546aa454f2a9554eaa95532aa155aaab5572ac155eaaa559aab1564ab155b2ad13fc845346134c63416155afffd56eab855e2ae957eabb55eaae557cac0560ab09586ac55622b19592ac75642b2bffeacb5662b355a0ad2567ab4d59cad5568ab5d5a8ad856dab595b2adc56d2b755bcadf5712b815c2ae6572ab8d40085634e9390656172fffaba55ceae45742ba95d8aeb576abb95deaf15792bc15e8af957b2bcd5f0af557babfbffeafb5802be95feafc57eac0560ab025832c0d608b08583ac25616b0a586ac39618b10587ac4d624b1458aac6540885834f93b066617afffac4562cb1758d2c61636b2158f2c9563ab1c58fac81644b26591ac9164eb295942ca9656b2cfffacb5660b2f5972cdd666b3259a2cc566cb3559caced674b3d59facf1670b3e5a0ad09680b445a2ad1940c85534e139c65c175fffad1d690b4b5a1ad3d692b4c5a52d3969ab525a82d456a6b555aa2d616b8b575acad596b6b645ad2d7fffeb5d5b0ad796c0b625b1ad956ccb685b52d9d6d2b6e5b7adad6dab715b62dcd6e0b755b92de13d883333d130461014f5ba2de7ffeb775bb2de96fcb7c5c02ded6fab7f5c0ae09706b845c32e2d70eb885c4fffd70ab8f5c62e2971cb915c82e49726b955ca2e5d72cb985cd2e71732b9d5cdae7973eba15d12e8d740ba55d22e9940485735293b466817bfffa81d750baa5d4ae9d758bae5d6aed175ebab5d92ec1762bb55db2eed770bb35dbfffd418bb95deaef9778bc7607b041822c1660bb04982ac18609b065828c1b60d307583ec1c6103085844c2460f2efd41485935313b866a17c612b099851fff611b09d85ac2961530b185ec2e615b0c5864c3461b30d5872c30619fffd86ec3861db0f1882c3d61d30f987ec426203119886c4a622312188ac4c625b11d89cc4d627b1418a2c546292f0541685e34f13bc66c17d62ab161893fff629b1598aec5962eb1898b4c5b62f317d8b8c60631b1958c8c61633319fffec68634b1a98d6c7263631b98dac70638b1bd8e6c7463b31d58eec7a63cb1ed8f8c7d63f31fd8f0c816412f0141086135393c066e17efffb20d900c86644b21190ac876473221914c8b646323d91ac92649b241922c9464afffd92cc9764cb26d930c9e64e3275934ca264fb281946ca1652329d950ca565332a595acaa65632b995ecb065a2f0941286035513c467017ffffb2c5964cab659b2d9970cb765ab2e9972cbc65fb301976cbd65f3305984cc4661fffd98ecc56633321992ccb665333199accf66733419a2cd7669b3499a8cd566db3619b2cdd66b33799b4cdf672af1941c85f35493cc67418166e7ffd9c2ce2673338d9c0ce8675339d9d6ce4674b3b19dacf2677b3c19e8cf1679b3dbffecf967733d59f6cf767c33f19f4cfd67f3401a02cff681b411a0cd08683b409a12d0a682b435a1cd0b687af0d41a86235413d0676182fffb451a18d12688344da22d1768b3455a32d1a68c3479a36d1d68fb471a4ad2169034a7ffed22691b491a50d2b69334b1a5ad2769534c5a60d2e69b34bda68d3369c34e9a6ad3769db4e5a78d3d69f2f1142286335593c8672180fffb50da80d3f6a0b511a84d496a3b515a90d4c6a73529a96d4f6a83535aa2d536a97ffdaacd576aa356dab4d556ae3561abad596afb579ac2d606b1358dacad666b2359dad0d6b6b6b5a9adcd6c6ba2f1542e86535613dc67c185fffa83d794d776b4b5d5aecd7a6bc35e5b90dc96e63729af8dcb6e7b739b9add06e9a841793fff6e93745baadd66ebb751bb0dda6edb771bbade16ef377dbc0de26f2378dbcadd96f3379dbd6de86bdaf4543286435713d46781836f4b7abffeded50e37b1bdcdf06f8b7d5be4def6f9b7d9be8dfb6fd37f1beedfd6fc7ffd436df96ffb7f9c00e01701b809c08e08703b825c1ae067063829c22e0f705b841c0ae12707384dc28e156c02f2143486635693e067e1865e9fffdc2ce1a70c3865c2ee1d70db87dc38e1e7103885c50e22712388dc4ae26716fffd7a4e27714b8b1c54e2e715b8bdc66e3071938d1c62e3771ab8d9c72e3b71c38f5c78e3e71fb8e9c82e446bf2f5544286735793d867a184fffb909c8ae40723b90dc90e46725b929c98e49727393dca0e51726b955ca4e56729b963ffee5472d395dcb2e5c72db979cbae60732397dcc4e63732b999ccee697353985cd0e6b73639b9cdae6f6beaf5943086c35993e8682188fff9ac5ce0e72738b9d1ceee75739b9d9cf2e7a73fb9e1cf6e7d73f3a01cf8e817417ffdd06e847451a39d0ce8574a3a1dd10e8b744ba31d1ae8f748ba39d20e9574b3a49d30e9374d3a65d36e9d6c5af5144086a35813e4680187fffb5fdd2ee9c7503a79d3eea3750ba91d4aea27533a9dd52eae7553ab5d50eab7587ffdb04eac7593abdd62eb475abacdd70eb675d3ae5d6eebb75e3b09d7aebf7603b11d8eec175f3b0dd8aec66c0af6143e86835c13fc68c18dfffbb21d94ecb764bb35d98ece767bb41da8ed176b3b49da6ed976d3b5ddb6ed876abb71dbcedd76ffffddc0ee4771bbb9dc2ee77713b99dd8ee8772bbaddd2eea776bbbdde0ef4779bbc5decef76b7aee9402848347935863a16477c3bd7ffeefa7793be5dfaefb77e3c05e00f0477f3c0de04f09782bc1de10f067857ffde1cf0c7893c2de1ef0d7883c45e26f1a78a3c61e2af1678dbc71e3cf1778ebc7de40f19790bc89e46f246c1af4143a87135d9408692190fffbca5e54f257933e0df02f827c23e15f0ef867c43e25f16f8a7c6be51f18f8f7c8fffdf26f907c73e49f2af997cb3e69f30f977cdbe71f3af9f7d03e79f42fa47d13ebdf46fa57d4be99f4ef276c4af6543c86d35913ec6841895113635f55fff7d43eb9f58fb17d6bec9f56fb37dcbed1f6afb07dc3ed9f6efbb7dd2893ffefc07de363df7afbe7dfbf05f84fc47e43f15f8cfc37e3bf25f94fcb7e6bf31fa2fce7e7bf41fa8f2e6c52f5d44a86b35a1410696192fffa1d9446f287e93cadfaafd67e9bf65faefda7ee3f85fb6fdd7ef3f61fc8fe37effffd0d2a2a79b3cc5fcafe07f13f9dfccfeb7f43fa5fd8fea7f83fb5fdcfef7fb3fc9fe2ff37fabfd1ff2f2d6c62f7945086f35b13f468818b6c73fe9ff0ffbfffbfde000ffd8024019ff90037ff3ffe005007805400600b00e805b642013fff804403202700d807c05202d010808c04a02b01880cc05e03901a80ec07a04701f80dc08a048f336c9af6d44e86e35a93f068618a6b84083ffed928134086055025813c0a2057029817c0b605903281840d205d03181ac0cdb23fff81b35c606f03881cc0f207703a81ec0fe08303e820410a087044823411609b047824412a092f2f6cbaf7545287035b93f868a18c825c143fff04c827c13a0a305282b414e0a905782c41560b306282dc1720b505d82f7ffe0bf061830418e0c9068832c19a0d306783541ae0db06e83641c20e706f83b41ca0e307583a41de0f2f306caaf8144c87535e140c6941916ca7ffde64f4383c41fe0f507d83e41fa10307b840420a10d0838424216111087844fffdb2cf4479a422e11508c846c24211d094849423e127095848c25a13109984d425e13709e84fc276140f396cc2f7d45a87735f14146981935ed42aa145fff84e42a21430a4854c29e14b0ad85742ae1610b1859c2b216b0af85a42cbffebe185b42e61770ba85f42fe1790bd860430a1870c186243161990d4863431e1930d18694356196f426d12f7145c87435e941869a194fffbd25e910d386b435e1910d886ec36e1b30da86e437e1bd0e687443b227f0e0873fffde8af47874c4ee27d13d89e44ea2811438a0c50a2891458a4451a29314b8a3c55229514c8a9453e1d6f4c6ccaf8d45887335d140469018ffffa021a650a68a8c5722ad1508abc5662bb1538aac56a2b115b8b245822bd1618affffdb350f28b2c59a2d1169404c59e2d516b8b645b62e116e8b7c5ca2e31738bac5da2e917c8c0c5e61d4f466cfafad46287835f941c69c195fffc3b61dd0f087dc5f62f517f8bf46022f71858c1c60a30d1848c3c62231718e8c57ffe1df10087a462619518f8c8464a3231938ca465a32b1988cbc66a33319b8ce467633d1a68d2467e1faf4d6ce2f8946088836794586ba1a479dfffe3411a78d4468e34b1aa8d646a63571ae8d946be35b1b08dac6c63711b38dd7ffe3791b979d46f637f1b48e1c70a3771be8e0470638d1c58db46863191778b145363891c78e5c7261fcf5b6d0afa146887936014246a0197fffc3fe3911cd870c72a3a11ce8e7bd2e3a51d18eb47523a71da8eac75e3b31db8ee3d2bfff1d88ef438e1f91e08efc7763c71e28f3c7963d31e68f247a23d71ee8f547b63e11ec8f7c7c6206f526cf2f9546687a360942069e1965e5fffde58f3587147ca3ef1f38fa47e23f91fa8fcc7ee3fb1fe8fac80e3ff200900bd3d7cf206fffbd4e409207872480a41120c902c82641d211908482a41f213906c84a42921890ac85a1f2f376c22f3942a85c35013a8662178fffc3364352197b6485e43721d910c88a44721c912c89e44922691448a645522b9177ffdea322d91648be19d23191c48ca46723b91a48c247523691bc8e647923e91fc8f6481241923491220cf5a6d32f99482889368145c6bc1a5fffc40a48f243921491649924b924492649b24f928493a4a3252929c95a4a925792ac967fff10592e49764b125a930c9964c5260932498e4cd268933c9aa4dd269936c9b24ed26b93ac9ee208f586d02fa545e87c36114286a2198878c9de1e7fff87ac9e65e72f49474be65ed27897acbe25f72fc97f4bde6132fa98044222152fdfffcc065ff303851cc2a61130c985cc3e61b30e988cc4262731298acc626434ad98a49fa1ecf386c2af3142685a35093a065e176fffc87a4debfb98fca066413169914c7a64732498ecc9a653325993ccaa65132d9a3fffd7d528a995ccca66728b99bccd266b21f99c4cea66d3399a44cf667f32c98bcc0a9594ae9a54a36202f6d6cdaff148688a36894606be1a6fffc42621727099dccfa69d34099e4d0a68334b9a84d3669334c9a8cd4a69f3549aafffe22110c9abcd4e73728f9aece1a6b93c59d84e7a6e33749afcd5a68b33098dcc1a9854d89ed4a32222f576d9aff948487b36994686c21a89b0ca43ffe88c889cd6a6c535e9b2cd8e6d13609b3cd926d53669b4ce266e73729f7fffe22536b948cdbe6ea81c9bd4de26ed37d9b64dee6ef3799bf54066f94b19c0d2c26ff4d69c04a4a24cf6f6da2ff548888b36914646c01a779f3d03fff25e5094e1252d3879c54a5e71138b9c64e3e71d38d9c8531295f3919cabd65464f5dfffca5272527d94c4e5a7273a19d94e6673b394a81530e73f4d79d152ca7394d99d1ca4e1eef3c6c32f3542885b35113a4660177fff9b0db4f1159d04e9274d3a59d3ca567513a99db4ece76b4c19d8d31698f4eba6d36dffff29b351cede22f3ba9dc4ed277b3c69e4cf2278f3b9a6353729d94b3a655996d1f4dd9e5ca7e234f5c6d1afb946c87d362142c6a41997a83d7ffff2729d5ceaa4f53ae9df49fe7813bf9e653229db3d4a77d3baccd4f0b483dbbffef549504a6a78727c9ddcf2a79f3ce9e6cf6e7a34dea78d4169c1692a64d2d2d774f29ee4ad2228f606d42fb546a87e36294306a619afffca0d46f3d092dcf4a7a71079f8cf6296b3d59eed3cea01506a8b599ecd16a5b522917fff1259514f7e5733e09fa538a7bd3f5a5c4f969e96a6a7bdaeaa07691a66d9aad535159f94a86232f5e6d22fbd47087f36314346a819b951ca9656f3e49f0cf8a96d3f0a84fffea153e39fb53d6a2f6b9a95daf2a376e4b7c7ffe5493f8953cfce5013fc9fdd36e80b4b7a65d41e9ed6e5a85db02d57696a6659b2df351aa034ada24ef736db300549088f36b14746c81abfffc33e2514079de5012a09408a955072a5f53faa05b56a61694a845a9eda16cfb677ffe7ef3f987c4fea1a1519a04d472a59542a97560adf56e3aac5af6d51693aa1d9a6da556da064ae2256f726daafe948e88e36a94706c61aa6dd7ffe81b4b9a05d506a5b41aaaa50c6aab556aa2db9aab56beb7e5b46da76fbb86fffe8254436c3d03a8334dfa99d5a6a89559abf556edfd6e7b6a5afed55695ac9d9aee215a8a174af2254f706dc2ffd48c88d36a146c6c41a9a0dc9ce83dfff85bd0767fb41fa70d38ea63532a8c5ba2dd36fdb875bfee23723b914f9e23141095d50c2a1bfffa1050be9f151da9b5c4ae036eab6bdb0ad5b698a6759bae4b55da10c9c6170eff6a32e353a881b33112a45e0137fffafc1e9d2999ff508a54d520a8f54d2a6b683aabda06d0167fb3f59f6cf967bb3d7ffd7d8f559544aeea6f40aa11d5aaaff594b925c3ee016ebb6b5b06d59697af459b6d055a9a194b26252f716de300149489136c147c6cc1ad88dcaaaa9155cfffd432a3f2b5a914ffeb2f715b935caee5173cb9ddceae73738b9bc4b3fff56b960516250555faa3d602b2b5aab93dc52e056ecb6c5b0ed5d699b4259bee7b5e7a22cb2e22cf616d62fc5474881364143c6ac19dfffd045e7ada9a19d09284f54ca90d52aa93587ac3551ab09583ae0d606b7f5beadeb6e7fff42679fcfa2bd7437a2256b6b31585ab7557aa97539a92543e9f54e5a6852eee595c2a1acb3623ef626d2afcd47688236494406ae19efffcfa5b552be9f550d281f4139f350e687143ca1b50fa88d448a23d16e8df459a36fffdb5b2bfa2d5142877428a0c500a7dd3d99e24ebe7353859b84d6e68d33198e4c1ee2d599a374b2a25af746ddb00949289036b94786ca1acfffcaf6b35596a1ed622b3911caced66eddb76ab955ca6ecf741bb2dd92ec7762bb0fffe23d56c9665172ac359ead5d626b8173fb96dc62e076eeb6cdb12d5f69ab42d9c2ed75eaa384b0625cf766deb00d49689236c94806ce1ae9437ffe5392d0a12d53a85b563ab7d6b2b5d5afaed5766bb15d7aeb5756ba95d3ae94a13fff2c3a20ca76bd944cae256c2b4158bab85592a9f53aa92d4429f74e6a68d2f2ecd5dda38cb3e23af646d5afc947288036394386aa19c7bad136885fffab8d5e2893576abad5d2ae7572ac557bab1d616b0ad852c27612b08fffdec745fa3950eabd35dcae2d6c6b4558dabd5596aa153ba9354469f94e7a6952f6ed1618a254aae260f776df301549889336d14846d01af6027ffe58d2ac9f6d0a6b49560abcdcfaed9740bbf5df6e2777bbbd5de6ef1777bbb7ffd7e9288967513ab955f4a2eddbabbf744b97dc6ae0b6f0b6ddb1ad6369cb43d9caf0161ea3a4b16264f796e0301d49c89536e148c6d41b1fffd17ab8d5c7a315732b87759ad95d0aead755baa5d4eea5751ba85d3ee9d74dba651ceb475b3fffd12eb915e2bbe5db6bdb743b975c66e096efb6d5b16d6169bb4359c6eaf617a304ab61f4f416c42f3d42c85d35213ac664179a01d05e5a3fffa0a515a8a347aa3cd1e28ef476a3ad226911487a435216909483a414ac3fff47ca32d15287f42aa0ad0027d73d69e0ceb272f3829b6cd6268732e98ccc12f075b5a47cb5a242f656d7afd947a88436594486b21a0fffbda250b42ca31d726b9d798bc15e06f2b77fbc9de4af23790bc7de3af1b78cbc5fffdecd2d3a29522ac335f1bc25da6eb5745b985c5ee0d6f1b6e5b1ed6569db4459cef2f5cda324a1e25ef7c6e1b0294a289836f94986da1b4fffcababb75efadbd786edf7adbca5eaef557a9bd45e9ef4d7a5bd25e8ef457a1bd07ffeb1f5b9954d78ec37796bc2ddc2eb7746b98dc6ee0f6f2b6edb22d6769eb44d9d2f5f5f2a464b5226cf7d6e2302d4a4899370149c6dc1b5fffb5ca1cb5f8afbd7da89f609acfd81ec0d605b02580ec05601b0057febfd5fdafe7ffe8c310db0e35cebe75deae5d6d2b4358cabbd58aa9b538a91d43a9f34e4a67d2eaeb1608a46cb4a262f786dfb01949a89436d94886d21b0fffcb1e5632ef9614b565af2eb9754ba65d12e79734b965c92e39714b865c12df96f7ffe5b12c4959ca7a51327492fc92a46b220905c7da3c31cc8dbc68a31b1788b1c53ae3960ba334bb2266f7a6e0b02149e89636e94906d61b2fffc43a8f7637adc58d6b6d633b1958c6c6162fb1758b6c5962bb1558a6c51627b1344d6917fffb0d5836be15e4ae7d6eab4b590abdd59aaa353ca93d44a9fb4e8a69d2faf33636a40cb2221ef566ceaf9145687235c940068e18ea34519ffff47ea3ed2029214a4a51d28a9434a0a4fd27a93b49ca4dd26a933498a4bfffe91d47fa35515688142ba0b50067d93d79e14eb67313839b74d6668932f98d4c16f5961da534bb6268f7b6e130254a089736f14946d81b3fffd83ac41622b10de6afdb7ecbf5dfaafd37e8bf3df9afcb7e4bf1df8afc37e0beffffebeb634af0582af5d79dbc45dceebd749b9a5c7ee156f5b705b2ed6d6a1b4659defe361fa52cbc226ef7e6e2b0314a689a37094a06de1b6a367ffefb9469957df66fb17d7beb5f56fa97d3be95f46fa17cfbe75f36f997cbbe552a3fff7f095951aef6379cbc3ddcaebb748b99dc7ae136f4b6fdb2ad6b6a0b45d9dafb7623a49cb6a246f6a6d8afe147e88636694506b61a29777fff03781aa53dfbb02f816c0ae053027812c08e04301f80ec06e03301780ac04fffe5b97f2beed246f6779ebc4ddd2ebf74ab9adc82e176f6b70db32d6f6a2b46d9e3031638a54cbc6270f7f6e330354a889b37114a46e01b7fffd256bf364cb06592ac93648b23d91ac8b644b21d90ac83640b1fd8fac7b63cb1dd2abfff639b12583ebf55e5ae856eeb4d591abe559eaa553da94544e9fd4e9a6a52fef6564da4a4b6e244f696d82fdd47c885366144c6b41a1fffd98ecc5661b30597ecbd65db2e596ecb5659b2c595ecad655b2a594eca5651b287ffec9d63ab12d842bf75e6ae8d6f2b4f592abed5a2aa753ea94d4529ff4eaa6ad303039664a55cbca272f806e3b0394aa89c37194a86e21b8a2bdf22f8f7c6fffdf12f877c2be0df02f7f7bebdedef2f777babdcdee2f6f7b6bdae067fff7efbed514ef6179bbc35dc6eb9747b995c76e116f3b6f5b26d6969fb4559d6f8b64ba494b66240f676d72fd547888336514446b019ffffe01f00d805c02600f005801c005ffeffd7fdbfe5feeff57f9bfc5fdefed7f5bfa6077fff7f3bef5f26f6979fbc55dd6ec174bb9b5c86e196f7b715b36d716a3b4759e701164fa4b4b76248f6b6d92fe548088736714546b81a3
open Friedland.Binary.PivotSteps
def mask := geometric 6174 6440
def z0 : State := (groupRows 6174 56 (row 14 21 21 P) 115 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 6174 mask 18 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 6174 mask 18 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 6174 mask 18 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 6174 mask 18 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 6174 mask 18 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 6174 mask 18 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 6174 mask 18 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 6174 mask 18 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 6174 mask 18 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 6174 mask 18 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 6174 mask 18 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 6174 mask 18 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 6174 mask 18 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 6174 mask 18 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 6174 mask 18 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 6174 mask 18 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 6174 mask 18 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 6174 mask 18 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 6174 mask 18 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 6174 mask 18 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 6174 mask 18 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 6174 mask 18 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 6174 mask 18 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 6174 mask 18 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 6174 mask 18 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 6174 mask 18 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 6174 mask 19 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 6174 mask 19 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 6174 mask 19 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 6174 mask 19 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 6174 mask 19 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 6174 mask 19 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 6174 mask 19 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 6174 mask 19 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 6174 mask 19 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 6174 mask 19 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 6174 mask 19 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 6174 mask 19 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 6174 mask 19 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 6174 mask 19 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 6174 mask 19 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 6174 mask 19 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 6174 mask 19 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 6174 mask 19 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 6174 mask 19 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 6174 mask 19 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 6174 mask 19 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 6174 mask 19 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 6174 mask 19 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 6174 mask 19 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 6174 mask 19 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 6174 mask 19 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 6174 mask 19 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 6174 mask 19 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 6174 mask 19 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 6174 mask 19 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 6174 mask 19 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 6174 mask 19 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 6174 mask 19 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 6174 mask 19 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 6174 mask 20 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 6174 mask 20 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 6174 mask 20 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 6174 mask 20 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 6174 mask 20 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 6174 mask 20 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 6174 mask 20 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 6174 mask 20 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 6174 mask 20 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 6174 mask 20 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 6174 mask 20 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 6174 mask 20 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 6174 mask 20 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 6174 mask 20 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 6174 mask 20 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 6174 mask 20 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 6174 mask 20 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 6174 mask 20 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 6174 mask 20 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 6174 mask 20 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 6174 mask 20 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 6174 mask 20 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 6174 mask 20 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 6174 mask 20 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 6174 mask 20 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 6174 mask 20 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 6174 mask 20 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 6174 mask 20 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 6174 mask 21 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 6174 mask 21 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 6174 mask 21 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 6174 mask 21 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 6174 mask 21 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 6174 mask 21 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 6174 mask 21 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 6174 mask 21 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 6174 mask 21 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 6174 mask 21 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 6174 mask 21 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 6174 mask 21 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 6174 mask 21 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 6174 mask 21 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 6174 mask 21 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 6174 mask 21 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 6174 mask 21 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 6174 mask 21 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 6174 mask 21 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 6174 mask 21 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 6174 mask 21 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 6174 mask 21 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 6174 mask 21 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 6174 mask 21 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 6174 mask 22 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 6174 mask 22 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 6174 mask 22 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 6174 mask 22 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 6174 mask 22 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 6174 mask 22 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 6174 mask 22 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 6174 mask 22 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 6174 mask 22 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 6174 mask 22 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 6174 mask 22 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 6174 mask 22 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 6174 mask 22 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 6174 mask 22 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 6174 mask 22 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 6174 mask 22 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 6174 mask 22 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 6174 mask 22 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 6174 mask 22 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 6174 mask 22 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 6174 mask 23 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 6174 mask 23 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 6174 mask 23 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 6174 mask 23 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 6174 mask 23 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 6174 mask 23 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 6174 mask 23 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 6174 mask 23 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 6174 mask 23 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 6174 mask 23 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 6174 mask 23 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 6174 mask 23 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 6174 mask 23 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 6174 mask 23 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 6174 mask 23 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 6174 mask 23 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 6174 mask 23 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 6174 mask 23 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 6174 mask 23 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 6174 mask 23 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 6174 mask 24 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 6174 mask 24 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 6174 mask 24 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 6174 mask 24 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 6174 mask 24 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 6174 mask 24 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 6174 mask 24 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 6174 mask 24 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 6174 mask 24 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 6174 mask 24 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 6174 mask 24 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 6174 mask 24 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 6174 mask 24 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 6174 mask 24 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 6174 mask 24 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 6174 mask 24 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 6174 mask 25 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 6174 mask 25 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 6174 mask 25 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 6174 mask 25 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 6174 mask 25 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 6174 mask 25 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 6174 mask 25 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 6174 mask 25 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 6174 mask 25 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 6174 mask 25 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 6174 mask 25 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 6174 mask 25 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 6174 mask 25 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 6174 mask 25 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 6174 mask 26 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 6174 mask 26 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 6174 mask 26 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 6174 mask 26 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 6174 mask 26 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 6174 mask 26 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 6174 mask 26 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 6174 mask 26 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 6174 mask 26 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 6174 mask 26 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 6174 mask 26 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 6174 mask 26 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 6174 mask 27 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 6174 mask 27 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 6174 mask 27 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 6174 mask 27 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 6174 mask 27 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 6174 mask 27 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 6174 mask 27 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 6174 mask 27 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 6174 mask 27 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 6174 mask 27 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 6174 mask 27 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 6174 mask 27 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 6174 mask 28 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 6174 mask 28 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 6174 mask 28 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 6174 mask 28 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 6174 mask 28 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 6174 mask 28 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 6174 mask 28 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 6174 mask 28 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 6174 mask 28 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 6174 mask 28 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 6174 mask 29 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 6174 mask 29 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 6174 mask 29 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 6174 mask 29 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 6174 mask 29 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 6174 mask 29 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 6174 mask 29 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 6174 mask 29 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 6174 mask 29 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 6174 mask 29 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 6174 mask 30 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 6174 mask 30 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 6174 mask 30 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 6174 mask 30 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 6174 mask 30 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 6174 mask 30 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 6174 mask 30 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 6174 mask 30 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 6174 mask 31 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 6174 mask 31 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 6174 mask 31 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 6174 mask 31 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 6174 mask 31 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 6174 mask 31 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 6174 mask 31 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 6174 mask 31 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 6174 mask 32 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 6174 mask 32 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 6174 mask 32 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 6174 mask 32 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 6174 mask 32 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 6174 mask 32 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 6174 mask 32 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 6174 mask 32 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 6174 mask 33 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 6174 mask 33 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 6174 mask 33 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 6174 mask 33 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 6174 mask 33 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 6174 mask 33 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 6174 mask 34 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 6174 mask 34 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 6174 mask 34 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 6174 mask 34 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 6174 mask 34 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 6174 mask 34 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 6174 mask 35 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 6174 mask 35 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 6174 mask 35 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 6174 mask 35 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 6174 mask 36 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 6174 mask 36 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 6174 mask 36 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 6174 mask 36 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 6174 mask 36 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 6174 mask 36 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 6174 mask 37 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 6174 mask 37 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 6174 mask 37 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 6174 mask 37 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 6174 mask 38 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 6174 mask 38 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 6174 mask 38 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 6174 mask 38 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 6174 mask 39 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 6174 mask 39 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 6174 mask 39 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 6174 mask 39 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 6174 mask 40 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 6174 mask 40 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 6174 mask 40 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 6174 mask 40 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 6174 mask 41 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 6174 mask 41 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 6174 mask 41 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 6174 mask 41 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 6174 mask 42 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 6174 mask 42 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 6174 mask 43 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 6174 mask 43 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 6174 mask 43 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 6174 mask 43 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 6174 mask 44 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 6174 mask 44 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 6174 mask 45 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 6174 mask 45 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 6174 mask 46 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 6174 mask 46 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 6174 mask 47 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 6174 mask 47 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 6174 mask 47 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 6174 mask 47 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 6174 mask 48 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 6174 mask 48 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 6174 mask 49 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 6174 mask 49 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 6174 mask 50 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 6174 mask 50 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 6174 mask 52 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 6174 mask 52 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 6174 mask 53 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 6174 mask 53 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 6174 mask 54 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 6174 mask 54 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 6174 mask 56 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 6174 mask 56 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 6174 mask 57 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 6174 mask 57 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 6174 mask 59 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 6174 mask 59 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 6174 mask 61 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 6174 mask 61 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 6174 mask 63 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 6174 mask 63 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 6174 mask 65 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 6174 mask 65 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 6174 mask 67 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 6174 mask 67 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 6174 mask 70 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 6174 mask 70 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 6174 mask 73 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 6174 mask 73 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 6174 mask 77 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 6174 mask 77 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 6174 mask 81 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 6174 mask 81 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 6174 mask 86 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 6174 mask 86 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 6174 mask 91 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 6174 mask 91 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 6174 mask 98 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 6174 mask 98 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 6174 mask 107 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 6174 mask 107 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 6174 mask 119 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 6174 mask 119 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 6174 mask 135 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 6174 mask 135 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 6174 mask 161 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 6174 mask 161 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 6174 mask 206 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 6174 mask 206 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 6174 mask 324 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 6174 mask 324 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 6174 mask 37 z180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 21 21 115 P 6406 ops=true :=
  PivotSteps.verify_of_pass 14 21 21 115 P 6406 ops (by decide) (by decide)
    (PivotSteps.append 6174 mask 18 6388 z0 z1 step0 (PivotSteps.append 6174 mask 18 6370 z1 z2 step1 (PivotSteps.append 6174 mask 18 6352 z2 z3 step2 (PivotSteps.append 6174 mask 18 6334 z3 z4 step3 (PivotSteps.append 6174 mask 18 6316 z4 z5 step4 (PivotSteps.append 6174 mask 18 6298 z5 z6 step5 (PivotSteps.append 6174 mask 18 6280 z6 z7 step6 (PivotSteps.append 6174 mask 18 6262 z7 z8 step7 (PivotSteps.append 6174 mask 18 6244 z8 z9 step8 (PivotSteps.append 6174 mask 18 6226 z9 z10 step9 (PivotSteps.append 6174 mask 18 6208 z10 z11 step10 (PivotSteps.append 6174 mask 18 6190 z11 z12 step11 (PivotSteps.append 6174 mask 18 6172 z12 z13 step12 (PivotSteps.append 6174 mask 19 6153 z13 z14 step13 (PivotSteps.append 6174 mask 19 6134 z14 z15 step14 (PivotSteps.append 6174 mask 19 6115 z15 z16 step15 (PivotSteps.append 6174 mask 19 6096 z16 z17 step16 (PivotSteps.append 6174 mask 19 6077 z17 z18 step17 (PivotSteps.append 6174 mask 19 6058 z18 z19 step18 (PivotSteps.append 6174 mask 19 6039 z19 z20 step19 (PivotSteps.append 6174 mask 19 6020 z20 z21 step20 (PivotSteps.append 6174 mask 19 6001 z21 z22 step21 (PivotSteps.append 6174 mask 19 5982 z22 z23 step22 (PivotSteps.append 6174 mask 19 5963 z23 z24 step23 (PivotSteps.append 6174 mask 19 5944 z24 z25 step24 (PivotSteps.append 6174 mask 19 5925 z25 z26 step25 (PivotSteps.append 6174 mask 19 5906 z26 z27 step26 (PivotSteps.append 6174 mask 19 5887 z27 z28 step27 (PivotSteps.append 6174 mask 19 5868 z28 z29 step28 (PivotSteps.append 6174 mask 19 5849 z29 z30 step29 (PivotSteps.append 6174 mask 20 5829 z30 z31 step30 (PivotSteps.append 6174 mask 20 5809 z31 z32 step31 (PivotSteps.append 6174 mask 20 5789 z32 z33 step32 (PivotSteps.append 6174 mask 20 5769 z33 z34 step33 (PivotSteps.append 6174 mask 20 5749 z34 z35 step34 (PivotSteps.append 6174 mask 20 5729 z35 z36 step35 (PivotSteps.append 6174 mask 20 5709 z36 z37 step36 (PivotSteps.append 6174 mask 20 5689 z37 z38 step37 (PivotSteps.append 6174 mask 20 5669 z38 z39 step38 (PivotSteps.append 6174 mask 20 5649 z39 z40 step39 (PivotSteps.append 6174 mask 20 5629 z40 z41 step40 (PivotSteps.append 6174 mask 20 5609 z41 z42 step41 (PivotSteps.append 6174 mask 20 5589 z42 z43 step42 (PivotSteps.append 6174 mask 20 5569 z43 z44 step43 (PivotSteps.append 6174 mask 21 5548 z44 z45 step44 (PivotSteps.append 6174 mask 21 5527 z45 z46 step45 (PivotSteps.append 6174 mask 21 5506 z46 z47 step46 (PivotSteps.append 6174 mask 21 5485 z47 z48 step47 (PivotSteps.append 6174 mask 21 5464 z48 z49 step48 (PivotSteps.append 6174 mask 21 5443 z49 z50 step49 (PivotSteps.append 6174 mask 21 5422 z50 z51 step50 (PivotSteps.append 6174 mask 21 5401 z51 z52 step51 (PivotSteps.append 6174 mask 21 5380 z52 z53 step52 (PivotSteps.append 6174 mask 21 5359 z53 z54 step53 (PivotSteps.append 6174 mask 21 5338 z54 z55 step54 (PivotSteps.append 6174 mask 21 5317 z55 z56 step55 (PivotSteps.append 6174 mask 22 5295 z56 z57 step56 (PivotSteps.append 6174 mask 22 5273 z57 z58 step57 (PivotSteps.append 6174 mask 22 5251 z58 z59 step58 (PivotSteps.append 6174 mask 22 5229 z59 z60 step59 (PivotSteps.append 6174 mask 22 5207 z60 z61 step60 (PivotSteps.append 6174 mask 22 5185 z61 z62 step61 (PivotSteps.append 6174 mask 22 5163 z62 z63 step62 (PivotSteps.append 6174 mask 22 5141 z63 z64 step63 (PivotSteps.append 6174 mask 22 5119 z64 z65 step64 (PivotSteps.append 6174 mask 22 5097 z65 z66 step65 (PivotSteps.append 6174 mask 23 5074 z66 z67 step66 (PivotSteps.append 6174 mask 23 5051 z67 z68 step67 (PivotSteps.append 6174 mask 23 5028 z68 z69 step68 (PivotSteps.append 6174 mask 23 5005 z69 z70 step69 (PivotSteps.append 6174 mask 23 4982 z70 z71 step70 (PivotSteps.append 6174 mask 23 4959 z71 z72 step71 (PivotSteps.append 6174 mask 23 4936 z72 z73 step72 (PivotSteps.append 6174 mask 23 4913 z73 z74 step73 (PivotSteps.append 6174 mask 23 4890 z74 z75 step74 (PivotSteps.append 6174 mask 23 4867 z75 z76 step75 (PivotSteps.append 6174 mask 24 4843 z76 z77 step76 (PivotSteps.append 6174 mask 24 4819 z77 z78 step77 (PivotSteps.append 6174 mask 24 4795 z78 z79 step78 (PivotSteps.append 6174 mask 24 4771 z79 z80 step79 (PivotSteps.append 6174 mask 24 4747 z80 z81 step80 (PivotSteps.append 6174 mask 24 4723 z81 z82 step81 (PivotSteps.append 6174 mask 24 4699 z82 z83 step82 (PivotSteps.append 6174 mask 24 4675 z83 z84 step83 (PivotSteps.append 6174 mask 25 4650 z84 z85 step84 (PivotSteps.append 6174 mask 25 4625 z85 z86 step85 (PivotSteps.append 6174 mask 25 4600 z86 z87 step86 (PivotSteps.append 6174 mask 25 4575 z87 z88 step87 (PivotSteps.append 6174 mask 25 4550 z88 z89 step88 (PivotSteps.append 6174 mask 25 4525 z89 z90 step89 (PivotSteps.append 6174 mask 25 4500 z90 z91 step90 (PivotSteps.append 6174 mask 26 4474 z91 z92 step91 (PivotSteps.append 6174 mask 26 4448 z92 z93 step92 (PivotSteps.append 6174 mask 26 4422 z93 z94 step93 (PivotSteps.append 6174 mask 26 4396 z94 z95 step94 (PivotSteps.append 6174 mask 26 4370 z95 z96 step95 (PivotSteps.append 6174 mask 26 4344 z96 z97 step96 (PivotSteps.append 6174 mask 27 4317 z97 z98 step97 (PivotSteps.append 6174 mask 27 4290 z98 z99 step98 (PivotSteps.append 6174 mask 27 4263 z99 z100 step99 (PivotSteps.append 6174 mask 27 4236 z100 z101 step100 (PivotSteps.append 6174 mask 27 4209 z101 z102 step101 (PivotSteps.append 6174 mask 27 4182 z102 z103 step102 (PivotSteps.append 6174 mask 28 4154 z103 z104 step103 (PivotSteps.append 6174 mask 28 4126 z104 z105 step104 (PivotSteps.append 6174 mask 28 4098 z105 z106 step105 (PivotSteps.append 6174 mask 28 4070 z106 z107 step106 (PivotSteps.append 6174 mask 28 4042 z107 z108 step107 (PivotSteps.append 6174 mask 29 4013 z108 z109 step108 (PivotSteps.append 6174 mask 29 3984 z109 z110 step109 (PivotSteps.append 6174 mask 29 3955 z110 z111 step110 (PivotSteps.append 6174 mask 29 3926 z111 z112 step111 (PivotSteps.append 6174 mask 29 3897 z112 z113 step112 (PivotSteps.append 6174 mask 30 3867 z113 z114 step113 (PivotSteps.append 6174 mask 30 3837 z114 z115 step114 (PivotSteps.append 6174 mask 30 3807 z115 z116 step115 (PivotSteps.append 6174 mask 30 3777 z116 z117 step116 (PivotSteps.append 6174 mask 31 3746 z117 z118 step117 (PivotSteps.append 6174 mask 31 3715 z118 z119 step118 (PivotSteps.append 6174 mask 31 3684 z119 z120 step119 (PivotSteps.append 6174 mask 31 3653 z120 z121 step120 (PivotSteps.append 6174 mask 32 3621 z121 z122 step121 (PivotSteps.append 6174 mask 32 3589 z122 z123 step122 (PivotSteps.append 6174 mask 32 3557 z123 z124 step123 (PivotSteps.append 6174 mask 32 3525 z124 z125 step124 (PivotSteps.append 6174 mask 33 3492 z125 z126 step125 (PivotSteps.append 6174 mask 33 3459 z126 z127 step126 (PivotSteps.append 6174 mask 33 3426 z127 z128 step127 (PivotSteps.append 6174 mask 34 3392 z128 z129 step128 (PivotSteps.append 6174 mask 34 3358 z129 z130 step129 (PivotSteps.append 6174 mask 34 3324 z130 z131 step130 (PivotSteps.append 6174 mask 35 3289 z131 z132 step131 (PivotSteps.append 6174 mask 35 3254 z132 z133 step132 (PivotSteps.append 6174 mask 36 3218 z133 z134 step133 (PivotSteps.append 6174 mask 36 3182 z134 z135 step134 (PivotSteps.append 6174 mask 36 3146 z135 z136 step135 (PivotSteps.append 6174 mask 37 3109 z136 z137 step136 (PivotSteps.append 6174 mask 37 3072 z137 z138 step137 (PivotSteps.append 6174 mask 38 3034 z138 z139 step138 (PivotSteps.append 6174 mask 38 2996 z139 z140 step139 (PivotSteps.append 6174 mask 39 2957 z140 z141 step140 (PivotSteps.append 6174 mask 39 2918 z141 z142 step141 (PivotSteps.append 6174 mask 40 2878 z142 z143 step142 (PivotSteps.append 6174 mask 40 2838 z143 z144 step143 (PivotSteps.append 6174 mask 41 2797 z144 z145 step144 (PivotSteps.append 6174 mask 41 2756 z145 z146 step145 (PivotSteps.append 6174 mask 42 2714 z146 z147 step146 (PivotSteps.append 6174 mask 43 2671 z147 z148 step147 (PivotSteps.append 6174 mask 43 2628 z148 z149 step148 (PivotSteps.append 6174 mask 44 2584 z149 z150 step149 (PivotSteps.append 6174 mask 45 2539 z150 z151 step150 (PivotSteps.append 6174 mask 46 2493 z151 z152 step151 (PivotSteps.append 6174 mask 47 2446 z152 z153 step152 (PivotSteps.append 6174 mask 47 2399 z153 z154 step153 (PivotSteps.append 6174 mask 48 2351 z154 z155 step154 (PivotSteps.append 6174 mask 49 2302 z155 z156 step155 (PivotSteps.append 6174 mask 50 2252 z156 z157 step156 (PivotSteps.append 6174 mask 52 2200 z157 z158 step157 (PivotSteps.append 6174 mask 53 2147 z158 z159 step158 (PivotSteps.append 6174 mask 54 2093 z159 z160 step159 (PivotSteps.append 6174 mask 56 2037 z160 z161 step160 (PivotSteps.append 6174 mask 57 1980 z161 z162 step161 (PivotSteps.append 6174 mask 59 1921 z162 z163 step162 (PivotSteps.append 6174 mask 61 1860 z163 z164 step163 (PivotSteps.append 6174 mask 63 1797 z164 z165 step164 (PivotSteps.append 6174 mask 65 1732 z165 z166 step165 (PivotSteps.append 6174 mask 67 1665 z166 z167 step166 (PivotSteps.append 6174 mask 70 1595 z167 z168 step167 (PivotSteps.append 6174 mask 73 1522 z168 z169 step168 (PivotSteps.append 6174 mask 77 1445 z169 z170 step169 (PivotSteps.append 6174 mask 81 1364 z170 z171 step170 (PivotSteps.append 6174 mask 86 1278 z171 z172 step171 (PivotSteps.append 6174 mask 91 1187 z172 z173 step172 (PivotSteps.append 6174 mask 98 1089 z173 z174 step173 (PivotSteps.append 6174 mask 107 982 z174 z175 step174 (PivotSteps.append 6174 mask 119 863 z175 z176 step175 (PivotSteps.append 6174 mask 135 728 z176 z177 step176 (PivotSteps.append 6174 mask 161 567 z177 z178 step177 (PivotSteps.append 6174 mask 206 361 z178 z179 step178 (PivotSteps.append 6174 mask 324 37 z179 z180 step179 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex6174

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness8000 : BoundedSquare 20 20 :=
  LiftTwo.bounded 20 20 Ex8000.P 8279 Ex8000.ops (by decide) (by decide) Ex8000.check

theorem witness6174 : BoundedSquare 14 21 :=
  LiftTwo.bounded 14 21 Ex6174.P 6406 Ex6174.ops (by decide) (by decide) Ex6174.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness8000
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness6174
