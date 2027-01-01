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
namespace Friedland.Binary.Ex7938
def P : Array Point := #[(221361,807918,1589546),(233373,882003,84902),(67874,2024727,1072221),(127384,849209,1925677),(205469,1740328,636093),(253703,999497,750884),(152931,1869948,1904451),(57264,1058406,292079),(73883,293069,1585037),(24860,1296814,1676469),(65669,2070433,1907877),(139609,2061051,1478854),(212394,1262281,1891980),(38526,650427,207122),(191322,154650,1885001),(222947,1434419,692474),(123770,1174015,211186),(92745,910525,663113),(160141,1343066,1914723),(53603,2027121,1158727),(125046,928396,1814687),(136670,546292,130610),(211034,1926161,1150706),(240123,29448,195606),(188667,1761799,836394),(186189,1729826,1646365),(175153,1311278,2397),(160406,1035108,1736575),(227437,698636,511519),(191439,682003,1475646),(228189,132088,400697),(240392,1190157,464947),(62552,1684737,2029079),(37355,1684390,1138733),(117433,191294,168708),(260368,671204,1835192),(133154,2092899,1956295),(128264,228711,632180),(144512,610462,1481767),(32719,1148067,697829),(213508,1934098,1133057),(53269,2021316,1676521),(158122,1147625,1232323),(75408,933210,192167),(156314,1673392,807197),(83112,1207228,507736),(76109,385601,397183),(215343,391601,69149),(160635,2057935,1377115),(68173,999358,144883),(23547,1423388,1588811),(34138,1838721,313630),(242059,81038,1766768),(21037,1883606,1466587),(241981,1739296,1133721),(179176,820608,1757131),(184886,1100112,578047),(136785,1702109,493883),(222688,451310,1877033),(178121,1236903,1730703),(248976,879595,1215709),(72145,944900,1033174),(173080,1344688,2089305),(183560,1922966,2060369),(207966,749455,172749),(85020,1285100,241906),(127519,1231185,1321515),(87890,1772257,399254),(63711,33993,1534045),(71051,245649,1479191),(57793,780267,1666362),(44691,697379,893662),(213887,130428,210990),(205290,306936,1793742),(182891,458802,94863),(214204,1203485,1330028),(238556,1964025,1120295),(157856,1427299,155183),(6999,260978,1331692),(49420,1271584,1740817),(150983,251020,820426),(23995,776240,1748699),(257037,243367,76320),(158730,45376,408087),(251929,2035689,387915),(188250,259827,1005026),(55202,1524956,1679288),(16014,1964967,1424695),(5973,1141345,892588),(162687,212862,1753015),(68137,146810,463113),(18867,1356702,631372),(91828,914503,378155),(16002,1056203,979646),(10323,1250920,211648),(183324,2072480,820566),(52260,545539,751945),(237083,1534273,986115),(219763,1892270,1926197),(149362,355310,1463177),(176329,426592,2027000),(201156,121742,1653916),(177263,331788,1772984),(42456,717882,1110388),(65717,245814,1251563),(241545,927600,1395877),(45828,27691,989071),(178594,859634,1887643),(149190,1834599,1066612),(240521,653150,1360913),(93626,815042,1756703),(172391,526244,321730),(146958,1448761,26081),(120050,1555195,165830),(88059,1549830,95833),(142691,589055,282775),(62949,1598380,1998858),(126309,738671,1279548),(75466,1412230,753300),(154738,1985806,1870542),(166134,1790495,1302493),(34694,1500763,650742),(101717,1569689,869098),(217292,1364896,169289),(400,1246919,403303),(183130,701292,335712),(62762,467871,1336724),(117476,794083,1489712),(229487,1413010,1191500),(229255,869074,66156),(105452,1828063,1471844),(148760,877085,1619391),(173591,1486894,98105),(43431,933972,133980),(67955,1471187,330693),(117012,1106402,1855866),(127734,1904298,1177352)]
def ops : ℕ := 0x1ffffffc0000050030008008003005001c010009006fffc016010006003801e014008805402401300b006802e01800c806c03801e010008403a01f011808804802801280a804c02701480bc05602c01700c406002dfff80c806803501b00dc06603801c80ec07403c02000f407c04101f811408c0430227ffc0840470240124096052026013c09c04a02681400a605c02881500aa05602b81640b005a02e816c0bc06103001880be06403181940ce06a03301a40d006b03601b7ffe06e03a01c00de07203a81c40e607603b81e80f007d03c81ec0f807e03ffffc1020800430208108085041821c11008b045023011a089047023c126090048825012a09204d025813a09904c025c1360a004e027813e0a2050829814a0a3052029c153fff05502a015a0ab05782b015c0b205802cc1680b105a82e016e0ba05b02e7ffe0bd05d82f81820bc05f830c1840c7064032418a0c006303301880cb065033419e0d406803381a60d206883541b00d906b035c1b40db06e83841b80de07103801be0e5fff83901cc0e707183a01d40e907603b81da0ef07803c41d60f4079fffc1ea0f907903d81f40f807b83f41fe0fb08083f020810308284181fc10208504002161070840434224109086043821e111088045022611608a845c23211cfff846023411b08f0474240121092848c23e122095049024e12609484ac26412809604b7ffe13009784c426c13309c06e43781bb0dd06f83801bf0e0871037a1c30e2872038e1c90e587283841cc0e3073839e1cd0e807503a21d20eb074c3b012efff87543b21da0eb87743b81db0ef07803ca1e20ef87843c81e60f187a03ce1e90f57ffc3d61ed0f807b03dc1f10fa07bc3e61f50fb07c83ee1f90fd07ec3f81fd10007e03fe1fe1010804406204102881c416206104082441820f105083841a1341080848426211fff885c42a21610a086043221a10d887443821e10f88844442201118893ffe22611288a445422711408ac45822d11708bc46223011a08cc46a23211b88e047223611d88e848823c11f08fc47a240120891448c242121891c49013afff892449424b126893049c25112a094849e25312b09404b625512b89704b225a12c7ffc4bc25d13089804c426512f898c4c826713309b04d026a13689a44d627113809b84e827213b09d44de27c13989e84fa27813b89e450027e13d89fc508135fff8a085022831428a2050e2861448a2c51428c1478a3452029414c8a4451c2921498a63ffe29b14a8a5852e29a14e0a8054229d14f0a8853e2a31528a9054e2a61548aa05582ab1550ab45622af1580ab856e2b21598ad456c2b415c8ae057813efff8af45742be1630afc5762c21600b0c5822c51638b105902ca1658b245a02cc1670b345a5fff1698b3c5ae2d116a0b545b02da16f0b585b22dd1710b6c5be2dc1700b845cc2e91738b8c5d42e41728bb05d02ed1758bb85e62ef17b8dc85ea13c1b98dd3ffe2f11ba8df06ee3761bc0de86f237d1bd8df870037f1c08e0c7043871c28e13ffe3891c30e2071c38c1c68e2871e38b1c80e5072c3951c88e487263981cd0e5c7403991ce8e6c73e39c1cf0e8474c3a21d20e8c7523a71d28ea05f013f1d50ebbffe3ab1d60eb475e3b11d98ed07603b21db0ee876a3b71dc8ef87703bb1defffc7803bf1e08f107783c21e18f1478c3c91e38f2879a3ce1e58f2079e3cc1e80f447a43d71e98f547a83d61ed0f647b03db1ee0f747c03de1ef8f905e813b1f10f9c7cbfff1f08fa07cc3eb1f18fa47d43ec1f78fc07da3f11f98fc87ee3f51fa7ffc7dc3f61fc0fe87f23fb1ff8ff48024021fe0ff8806405200101080c407204902081640a206903082640e2079044820414209105482c41720d10785ec13d20c7ffc84041b20e106483a42220f9098842423213909484842821510a485642d217fffc85843021910b886a43321890d086c43821d90dc87243e21e910887843a22290fc88644122311008884492241128898447226912c89e44e22811485f2140228fffc8a645422b115c8aa45b22c91788b045d22f91708b446023091908c4465231fffc8cc468234919c8d646c23511b88da46f23811c48e647223a11d88ee47523e11e08f447923e91ec8fc47f240920090a483241121091248824512305f6142fff923890c48f248121c91a491245924892849524b925892649c24c126c9324a224d7ffc94049d24f127c9424a325312949484a825392b09544ae25892c895a4af25812d0a5652e29614b4a5e53229894c0a6653429b94d4a7453829d92d45f8143fff94e4a7853d29b14f8a7e5402a31508a885452a4150ca825472a61524aa654a2a77ffca965522a81534a9e5512ac1554aa85592ad1558aae55c2ad9580aba55f2b09588aca5632b21578acc5672b495a0ad456b2b815b4ad85732ba12cc5f41412b77ffcaea5762b895c8af05792b795dcaf657c2bd15f4afc57f2c19604b045802c47ffcb0858a2c29618b0e58b2c79624b205912c71630b245942c69654b265982cb1678b2e59a2ce166cb3259d2d1167cb465a02d096a0b485a52d312e4600147fff969cb525ae2d516b4b605ab2d616c4b5e5b22d996d0b6a5b72db16ecb705b92df96ebffe5bc2df16f4b805c22e09710b8a5c72e31720b965ce2e19724b9a5ca2e79744b985d22e99740bae5d62ec9750bb65d82ea9768bba5dc2ef12d85fa144fff977cbc05e42f09788bc65e72f31794bd05ea2f797a4bd65ec2f697c0be65ee2f8fffcbe85f52f917e0bee5f92fd97f0bfa5fe30117d8bf45ff3001804c086053019818c146083061824c0e60b3069848c1c60f308984cc2861730a92e05fe146308185bffe61830f9864c3661a30e9870c3c6203109888c4c6253141890c4662931618abffe62731598c4c5e63031918b4c6a62e31a18d8c7063931b98ecc6663c31f18f4c7463f3201904c946423219910c90645323191cc9264d32592dc5fc145326194cc9e64efff9940ca865132a995cca465832e1958cb265a32f197ccb665d332fffccc2663330199ccd266833599b8cd466633619b4ce26e43729b9cce06e63749ba8ddc6eb3779bb0de06e83769bc4df26f237b1bd0de66f533912e860214837c1bdcdf5fff37f9bf0df670037e9bf8e047043809c14e0c7033839c2ce127083857ffce1870d3899c38e207123889c54e2e7143879c58e3071b38f1c64e3871a38f9c84e3a7223941c80e467253921c9ce4c72a3959cb0e5272d33792f860a14c3981cbce5c7313999ccbffe73439a9cd8e6e73b39c1cf0e7273d3a19ce8e7c74039ffffce887413a11d14e8c7473a49d34e9074a3a61d2ce9e74e3a89d40ea47543aa9d60ea67593ab1d68eae75b3ae1d74ebc75f3b01d88ec276333a92f060614a3b21d9bffe7653b49d9ced076a3b59db0eda76e3b89dc0ede7723ba1dd4ee67773bb1de3ffe77a3bd9de4ef87833be9df8efe7823c01e10f027853c31e1cf107893c61e28f1678e3c69e4cf1e7903ca1e44f247963cc1e5cf2a79b33a12ec604149fff9e64f3479c3ce9e84f3c79f3d01e88f487a53d19e98f4e7a83d49ea8f587ab3d79ec7ffe7ad3d91eccf5c7b03dc1ed0f6a7ba3dd9ed8f787b73de9ef8f727bf3e11f00f827c33e31f1cf8a7c43e41f2cf927ca3e69f30fa07ce339930060e14efff9f3cfa47d13e99f50fb47db3eb9f58fb87d53ec9f60fbc7df3ee9f80fc27e23f29f9bffe7e33f41f90fce7ea3f59fa4fdc7ef3f61fb4fe27f23f81fecfea7f33fb1fd0fee7f83fc9ff0ff47fe4001ff4ffe801402201500480833e9310616152fffa00d012806403a02901880b406a04101e811407204902681540a205903281840bfffd03881e40fa069040821411a09104482741420a504a82c41520ad05a82e418209906c83244ea28113c8a2450a27d14c8a3452a2a914883733f1314618153fffa29d1588a8455a2a515a8af45722c91688b0458a2cd1708b545ea2dd1728ba45b22fbffe8bc45da2fd1808c2460a3111868c7464a3311908c6469a32918a8cb466a3391a08d246aa3591b28cf46d23511a28d846ba3711c083433b930861215046f7ffd1c68db46ea3851be8e747123991d48e547223a51d08eb476a3b91d88f2477a3d11e08f5478a3cd1effff47b23e51f08fc47d23ed204900480a3fd20690447f23f520a906484241d21290a485a43521890e488a44122481d33212ac5e4139fffa45121e917489a45522c91a48c246523691c48fa47523c9204912485246924493249fffe928495249525292c496a4ad25c92f49824c526493349a24dd26a93949d24f126c93b49f24e127a94049fa5052849444a3a52128a83533e130c614151fffa51929294a4a5a53928694d4a6254129e9514a9254d2a89564aaa55d2b095b4ad25652c295dfffa5712bc95f4b125812c89654b3259d2c69684b525ad2da96c4b4a5bd2dc9744b925c52e69764bba5d52f09704bd25ed2f882f33b12f460814bfffa5f92f297d4c0260530697f4c1261130a9874c3262131298b4c6262931a98e4c7a643ffe9914c926553269964cc26513329974cea66d33e99a4ce268534099e4d1269d34a9a64d1a6913549a84d4a6b13569ae4d826b5364839340131c61c155fffa6bd3629b34da26f136a9ba4db26dd37c9bb4dc26fd3729c04e0a6f53849c84e2a719389fff4e3a7253869cb4e527353989cf4e8a74939c9d34e827553ac9d74ed27653b09de4eda77d3cc9e24f0a7713ba9e04f3a78d3c883a33c932061e156fffa7b93d09e94f2a7b53de9eb4f827c93e6a5952ba9594b0a5c52ea9694bca5b52fa9854c4a635327ffd4c0a68535a9a94d8a69532a9994cea6d537a9c54dca7453829cd4eaa7253ba9d94f0a7b53d29e54f8a7e53eaa013e283833d931861a154fffaa05506a8253faa2150ca84545aa15520a895462a1d522a8a546aa3951ea92549aa5d52dfff54aaa65528a9854daa7153aa9a54f2a7d542aa05512a91546aa55542a9d552aa65552ab1556aad558aac155caaf559aac93e883b33f9324620157fffaad156aab755b2ae5570aba55e2aed57aabf560aaf9580ac65612b11586ac5563ab25597fff5642b39594acf5662b415a2ad2569ab355a8ad556c2b595aead956dab695baade56e2b855c4adf5702b8d5caae65722b9d3ee83e342933062615afffaba15d2aea5772bb55d6aec577abc95e0af6578abd55e6af757a2bf55f0af957d7ffd5feafb57f2c05600b035832c095f8b075822c15612b0a5882c21616b0d58a2c3961eb0c5892c5562eb16589ac61622b1958dac693f083f340933462815b58e7ffd63cb1d58fac85646b205912c9564cb245952c9d650b2c594acbd65ab2b599fffd66ab2e598acc966eb3059dacd9670b3459cace9680b3e59e2d05686b455a22cf567eb475a12d19692b485a62d3969ab4a5a7ad413ea83c34193286221585a5fffd6a2b525a9ad556aeb565aa2d616b2b5a5b02d6d6bab5e5ae2d896c6b615afad93ffeb685b2ad996d8b6a5b3ada56d6b6f5b6adb96e0b715ba2dd96eab795bbadc96f0b735bd2ded6fab7c5c02e05704b7e5c2ae193f4841341133c62c15d5bffffd706b845c52e1d710b895c5ae3171cb8f5ca2e45720b925caae6972eb935cb7ffd732b9b5cc2e7573cb9c5d0ae8174eba25d22e7d74cba85d52ea5756bae5d6b04181ec11609305d762c14609b055766c1660c2eb13f2840343133862a15c60eb065835fff60db071840c1e60fb089846c2161230a584ac26613b0a1856c2d618fffd854c2c617b0cd85cc3261830d186ac3661bb0e1874c3b61cb0f9878c3d620b0fd880c436223115890c476213119898c496252ebd3ec83d342132c624159343fffd896c4d629313d8a0c4e628b1518aec5362ab1598b0c5962db1698bac5e62e7ffcd10c5f630318d8c2c62632b1918d2c66634319d8d4c6b63631b58dcc6f63831cd8e4c7463b31c58eac7763d31e18f6c7f63caec13f6842344934062e15e63e31fbffec7d6403205904c83642b21190cc876443241916c8a647b225918c8e646b24bffec9164e3251926c9564b325d932c9864d326d93aca164fb279946ca0651329194aca665432a594ecab657b2a995acb16562ed13fa84434593486321606577ffd960cb465932cd96acb665c32e9972cbb65e32f596ecbe660b30998acbf6607ffd988cc7664b30d98cccb666332999ccc8669b33599ecd066a33499a2cd566d33599aecd966db3899b0cdc66eb3799bece06722ec9404849348135c63c165670b3a3ffebb667333a59d4ce5671b39d9d6cec67733bd9eaced678b3d19e0cf267b33e9776cf3fffb3dd9f0cf967db3f59fcd0067e33fda04d066823405a0ed08681b415a12d0a685b435a18d0e688343da28d12688aee13fe8463469350636162fffb44da2ad1668bb461a32d1b68d3479a38d1d68fb481a4cd216913491a46d25693b4a1a54d29fffb4b9a56d2c696b4bda60d32698b4d9a66d3469ab4dda70d3d69db4e5a7cd3a69e34fda80d416a2b50da84d486a22ee540084734713546381636a57ffda92d4d6a3b52da98d4f6a73541aa2d536aa3549ab0d596aeb55daacd5a6aafffdab6d5f6b03585ac4d636b33595ac8d676b535adad2d686e43729aded6c6e4b72db9adcc6e83749b9edd16ec374dba8dce6b6aed53f8843345134463015ffffb755bacdd96ebb769bb8ddb6eeb779bc4de16f0377dbc6de56f2379dbccde86f5fffdbd2dec6f537bdbdadf06f737c5be4df86fbb7d1becdfa6f9b7edbf2df56ff37f1bfae006ffb805c08e02701b81dc0ce096b8aef140684a348936063e166fffb815c10e0b7063835c14e0e707b841c22e12709b855c28e1770cb861c2ce1a70e7ffdc36e1f70f3875c42e22711b881c4ae26714389dc48e2b714b8a9c58e2e71838b5c6ee2f718b8c9c68e3571b38e1c66e3b6b72efd40c84d34a136c64416971cfffdc74e3c71f38f5c82e4071fb909c88e437233929c92e48722b92dc98e47726b939c9ee52fffb941ca2e5372a3961caae5772d396dcace5c72fb975cb2e5e731398dcc0e657323999ccee6173439a9cd2e6b6ba2ef940a84c349936864216873639b7ffee7073939b9ce6e6f738b9d1cece7773ab9e9cf0e7973db9f1cfce7d7417ffdd02e7f742ba01d06e8a7423a19d10e87745ba25d1ae8e747ba41d18e93748ba55d28e9674c3a49d2ee9974dba71d34e9d6bb2ef540884b349136464016774f3a87ffee9f7503a89d48ea5751ba9dd4ceab754baa9d5aea87563ab9d66eaf7593ac1d6aeb175a3adfffeeb875b3ae5d74ebb75ebaf9d80ebf761baf1d8cec17613b11d8aec77653b21d92ecb7663b49d9cecd6ae2e8d3d483133c12fc60c14d767bb41da6ed4fffbb5dda2ed576e3b65daceda76f3b6ddbaee176c3b7ddc4ee37703b91dcaee6fffbb9ddd2ee8775bba9de4ef07773bbdde2ef6779bbd5de8ef777cbbe1df4efd77dbbf1e00efe780bc11e04f036be2f0d41485134c137c64c16dfffbc1de14f06785bc15e10f097873c31e20f12786bc4de28f1a788bc59e1ef1c78c3c57ffef1b78cbc7de3af1e7903e11e42f23793bc89e48f26792bca9e50f2e7c2be05f04f837c5be19f0ef8d7c43e29f1cf2d6baaf0541084f34b137464816b7c67ffdf22f8f7c83e49f26f977cabe51f12f987ccbe69f38f9b7cebe7df3cfa07d13e59f42fa4fffbea1f46fa57d33ea9f4efab7d7bea5f5afae7d93eb1f60fb37d8bed1f70fba7dfbed5f6cfb77dcbeedf7af2f6bcaf0140e84e34a937064616afffbef9f80fbc7e0bf15f84fc37e23f19f90fc77e73f25f94fcb7e63f45f9efcd7e97ffdfa6fd07eb3f51faefd57edbf65fb4fd87ee3f75fbcfe07efbf85fc4fe67f23f95fd6fe37f53f9dfdefec7f73fa1fdaf316beaf1141685234c938064e16efffbfc5fe0fe97f9bfd9fe4ff47fabfe1feeffb7fcbfe9ffaffc8004006006ffe8013ffe00f004fffc02200b00a806c01a017009808403202300e807c04a02701580a405e02d01980d406e03901880f408203af306bc2f0941285034b937864a16c799408a03ffff811c09204f0258134086059028814c0ba05b02b81540be0650338187ffe062f3481a40da06b03c81bc0e607703a81c40f607d04081fc106085043822411608f049824411a09504b82641420a2f356bd2f2542085734f1394658173fffc13609f04e829414e0af05682a41560b105b82cc16a0b905f830c1820bb0668317ffe0cb064831c19e0bd06883641a60db06e835c1be0e106a838c1ca0e907583bc1ce0fb07683cc1ee0f107a84041f20fcf336bbaf1941a85434d9388652170fffc20a10308483fc20e10b086845422e10f089846422211b090847423e123092849fffe12b09484b425e13109984d427e13909d84dc28213d0a4851428e14d0a1852c2a214f0a985542ba1570ad857c2c216af366bf2f1541885334d138465016f859c2ca1630acfffc2d216f0bb85f42da1750c086142f21830c386542f617f0c7862431618dfff864432619b0cc869c3461ab0d2865c33a1a90d6867c36e1b30d886bc3721b50dd89d43822790de89ec5021c2f376bdaf2942285834f939865a174fffc37e27713e89fc5062851448a2c50e28d1478a4c52e29114a8a6453e29b14e8a8c39e2abfff8a845662a51568aa456e2a71578ad45722bd1588aec58a2c315f8b1c5922c11658b4459a2cf16c8b4c5aa1c6f386bfaf1d41c85534e138c654171795c5ba2d7fff8b8c5be2db1708b9c5d62e91728bb45e62ef17b8bf45ea2f91788bfbce63031828befffe3011848c1c61a30b1878c4c63631118a8c5c64231f18c8c7464a3271918ca465a32b1988cbc66a1c4f296b82edd3fc845346134c6341618ccfffe33919b8cf46763451a38cfc6863411a48d2c69e3511a68d5c6be3591a98d546b7fff1ae8d8c6ca3611b58d9c6d236f1b68dc46ea3731be8ddc6f237b1bf8e047063871c28e2471e3911c98e2c71a1c8f3a6c0af2141e85634e9390656172fffc7363951cb8e6473e3a31ce8e8474e3a91d28eac75a3af1da8ec47663b71dc8ef4783fff1dd8efc78e3c91e58f0c78a3cf1e98f4479a3d51ee8f5c7be3d91ed8f847ca3e71f58fa47c63ef1f68fcc7e21d0f3c6c1af4142e85e35293b066617afffc7ea3f71fc8fec7fa4032008ffc812405207902c81a407208904c82a41720d907483e421211fffc85242521590b483242f219909c86e43121c90ec86a43d21f911c882445221912489644d228914c89e1d4f3b6c02f2d424859350139c65c175fffc8aa45722e916c8b2463230917c8ca469238919c8d646d23791e48e647523f91dc8f648123e920c913fff243923490a48b248926493648f250924c92a49d24f925c9464a525392a496a4ab25c92bc95a1a0f176af2e953d883333d130461014f92ec963fff25b92cc97a4c125f931c9924c3265933498a4cf26a934c9ae4d126f9367ffe4db27593749c24e5277939c9e64f527693e4a024f127493dca064fb27e93fca0a509288941ca1650f2899434a2e1ccf3d6c4af4543085f35313b466817bfffc3a651b28a9464a465212939474a3e52529594a4a5a53129794cca6a53729c9507ffe1e129d950caae53f2a2979cbd25eb2fa97dcbda5f32fc97bcbf65f12ff97f4c066073009824c1660d3089814a8e1dcf446c52f4943286035393b866a17c984cc2a619fff983cc2e62330d9874c42627312987cc5662d31898d4c6663b31498bfffe63731c98fcc8264b32198f4c8a6473269924caa64f32e9944cb2653330997ccae665331999ccd266b33899b4a961def426c12f4d43486135413bc66c17d99cccf265bfff99bccea67733d9a0cd1a67d33f9a14d0e6813449a3cd266913459a54d2ffff34c9a6cd3a69f3569a84d4a6a33549aacd4e6af3589ad4d666b735e9aecd7e6c13619b14d8e6b93659b34a921d6f456c5af5143686235493c066e17efffcd9e6c936a9b6cda26d336b9b94db26dd36f9b84dce6e33769bbcdd26eb3789bcfffe6f537b9becdfe6f93829c04e066fd3869c1ce1270f3859c44e2e7193899c54e3672338e9c84e4a7273949cc4a9a1d8f476c72f5543886335513c467017ffffce5672d38f9cbce6a73939b9ccce7a73b3a09d1ce9273f3a19d14e9674d3a89d3fffe7573a99d54eb275b3af9d74ec27633b39d94ed276b3bb9dbceda7713b99dfcef277b3c19dd4f0a77d3c39e4caaa1e4f436c6af5d43c86535613cc6741819e07ffe78b3c69e54f1e7893cc9e74f2e79f3c89e6cf427a33d69e9cf527b13d59ebcf6bfff3dd9e94f667bf3db9ee4f827bd3e19f14f927cb3e39f3cfa27d53ec9f5cf9a7db3ee9f4cfc67e53ef9f9ca9e1e2f466c62f6143e86635693d0676182fffcfe27e13f69fa4fde7eb3fb9fd4fe67fb3fe9fe500a7ff401a01d002813405a025037fff406a03d02281940fa05504282340ba075056829412a0d504e831417a0e507a83341ba0fd076841421a114aa21daf486c7af5943a86435593c8672180fffd09e849423a12d0a284d42da15d0a6859430a1950ba85f433a1a50c686b437a1b7ffe87543ba1c50fe87d439a2050f288343da21d10a88b444a23511e89344aa24512e89944fa28d13a8a5450a2c4aa61f6f496c82f6d44486935813dc67c185fffc3ce55d45ba26d1668b545ea2e51769594ada5852ba8c14afa59d2ca9634b4a5bc3d255bfffa5b52d69734baa5dd2e29794bea5fd3029834c5a61530e9894c6a64531e9934bda65532e99f4cca2fcad61faf4b6c92f6544086735713d4678183a66d33bfff4d187ad3429a54d4a6ad3669ad4d3a6bd36a9b14dfa6f53829b74e1a6e7ffe1ff4dda71d38a9c94e5a73d39a9d14eca75d3b69e34eaa7853ba9eb4f3a77d3d29d34f6a7953de9f14f9a324ab21fcf4a6c8af7144686a35893e067e18695bfffe9f54fea7e53f69f7501a7fd40ea01502a825416a19506a84541ea1350aa88fffe56d50ba86d442a1d512a87d44ea2f514a8b5462a2b51ba8cd46aa3b51fa8e5486a41522a91d47aa4b528a314ae6200f4c6c9af6944286835793d867a184fffd49aa53524a95d49ea5952aa97d4baa6152da9954cea69535a98d4e6a6d53aa9bd4f3fff538a9f54eea7b540a9fd50aa83544aa4550ea8d547aa4d52aa9754daa75516a9954faa8554aaa3553a30caea1f8f506cbaf7944a86c35993e8682188fffb656aa9556aaad562ab7559aabd56aabb55eab1d572abf561ab15592ac1565ab37ffeacf568ab735caad5569abc55aead956fab6d5c2ae3573abad5caae9579abd55daaf9577abf55f6aff581a37cae2208f4e6ca2f7544886b35913e4680187fffd18eaf7580ac2560ab07587ac2d622b13586ac5562eb1b592ac75646b1958faca7ffe8cd590acb564eb2b598accd65eb3959aacf5676b3759fad0569ab435a3ad256a2b575a5ad1569eb535aaa32caf2206f556ce2f8d45487135c13fc68c18dfffd6b2b5d5afad6d6c6b615b2ad9d6d2b715b5add56dab6f5bdadf56eeb7f5bcadcd702b855c1ae1fffeb895c8ae3d74ab8b5cbae3572aba15ccae4d73eb9b5ceae8d74eba95d8aebd756bb55dba29ca7a1caf2c6b9aee9402848347935863a164aee5767fff5deaeb5776bc35dfaf05796bc95e8af1579ebcd5edaf4d7aebd95eaaf77ffebe55f0afb57bebe75f1afa57d6bef5feafc57f2bf35faaffd802c055fbb00d80ec095fdb02d81ac0f608a33cad2202f586cfaf9945a87435d9408692190fffd836c1d609b05599eccb666b3459a6cd766ab3659b6cdf66eb38d9e2ce1673b3afffecef674b3959dacf367db3d59facf967bb3fda02d03683b425a0ad0b688b435a4ed0f689b46da2ad1760ba36caf6204f516cb2f7d44c86d35a13ec68418988351c6d1dfffb465a4ad21695b48da5ad1f697b4eda62d33694b4e5a6ad3769fb4f4423fff6a4b5051ced436a2b51da96d4d6a8b565aa6d556a7b55dab6d5d6afb58dac2d6b6b2b59dad2d71612a374aee212f4f6cc2fa145e87635e9410696192fffbd6a20f60cb5b583ed736bab5bdaf6d776beb605b16d7f6c1b615af2d916c7b61fffde9b10eb0d5856d936c4b635b2ed956cfb665b36da16ceb6a5b46da56d3b6d5b5adab6d7b6cdb62dbb611a384b0a20af536cd2f8545086f35b13f468818ba395b7adb96dffffdb6edc96e1b745baadc16e7b715b8edcd6ebb775b96dd36f2b77d1d2ddbfffb765bc2def6f1b79dbe2df56f4b7adbdadf36fcb7edbeee016feb80dc0ae0f703b7fdc1ae11617a3bcafe216f526ccaf8144e86e35a93f068618aa2a5c13fff476b855c16e1d709b85dc32e1f70db89dc46e21716b8a5c62e25715b8cdc5e8ebfffb8d5156e3771cb8edc82e3f71eb90dc8ee4b722b925c9ae4f728b955ca6e6372bb965cbae5b613a3dcb06218f546cdaf8945287035b93f868a18cb97dcd3fff730b99dccae6b736b9d5cdee7173bb9e5ce6e7b746b9fdd02e7d741ba17ffee87745ba25d1ee9174cba4dd2ae9b74bba75d3eea3752ba85d52eaf753bad5d5aeab759bac5d6eebb614a3ccb12214f596d02f9d45c87535e140c694191a3c7ffec2d627bae5d8eebd761bb05d8aecb75fbb25d9aed5767bb45da6ed976bbb6fffe8f5628b0c5dbeedd770bb8ddd2ee5778bbb5dceeef779bbaddeaef977dbbf5deeeff782bc1de06f0961da3e4b0e21af5b6d12fa546087735f141469819395f5e3af0dfffbc05e32f0b788bc6de2ef13791bc95e3ef29795bcbde42f33793bcc5e5bfff2c5bcd5e76f3f79ebd15e8ef417a1bd25e9af4f7a5bd45ea6f617b8bd55eaef5b7b5bdb5ee6f5f626a434b02222f5c6d0afa946287835f941869a194fffd8b6c597b7bdd5eeef597bcbe0defef7b7bebe05f0ef857cabe65f430477c4be5fffec5362bbe6e07f045821c10607b049827c12e09b051829c1660ab05b82fc15e0e305d830c1b60cef9f630a3ecb1e220f576cf2f9545887335d140469018ffffbbb282d78ac1ae103075834c1de0f7083837c1ce0fb07983fc246113085845c21fffe8fd7d6c24e12b09984d776e12f09d84fc2861470a9852c29e15b0ab857c2ce16b0b1860c32e176f9d62aa41cb3e22af5d6d1afad464879360141c69c195fffdf46fa57d4befe1870bd863c3161930bf869c33e19b0d5868c35e1b30df872c377ffefa77e4bec61b6f5d873c3a61db0eb877c3c61eb0f387cc3de1fb0fb87fc40620710588ac44620efc3631a404b1a228f6c6d9afe948288836794586ba1a4b0fffff10988bc46621f11388ec48623711f892c4b624f123894c4ce257139897c4f7fff14189db0f6287147898c53e29b13f8a2c5262971558a9c4d62170e185bc2360c71518abc57e2b6fc563fa42cb32224f5f6d22fb546887b36114246a0197fffdf8f1598b1be2e2bb1698b2c59d8bf16d8b5c5d62e316f8bec5ce2ef17b8bfc6058bbfff8bcc615f1efc18c4c61e30718f8c6c65e32719b8cac64633319f8d2c6763471a98d0c69e356fcf636a414b2622ef5e6d2afb146687a360942069e196957fffec21619be3635b1b78d7c6c63731c18dec6ee37f1c38e2c6ce39f1c78e4c72d8ce5978eafffd8df1d18ebbe4639b1d98f0c74e3b71e58f5c7a63bb1e78f7c78e3db1f18fcc7ce3eafbb61ba344aca1f2f406c22f3942a85c35193a8662178fffdec71fd8fdb2863ef1ff901c82e41b20f900c84e42f21190ac86643721d90fc897ffec6b911c88644ef65915c8e645b22f91fc8c645323d91ac8de477241922c91e487249925c9564a2fd563ea454b2a24af6d6da2fed484889368145c6bc1a5fffdf9b257927c9364a726192fc9664b7263933c9a64cb26b936c9be4eb27193bc9ce4f7fff7e9ca0650727993eca2e52728d944ca4651f29594cca5e53b2a594dca8e5432b594fcace57efd163ca424b36226f606d32fb946a87c36194286a2198beae56efaffffbece5773af9d8cb967773b595ccece7733bf9e0cf1676f3db9decf25fb2fdd9e1fffe7973c79e7bc3e7bb3d99f0cf7e7cf3e39f2cfae7d33ef9f6cfce7f340bb91cfc658afb561ca34cac21eef3e6c2af3142685a35093a065e176fffe40b2a72dfd01e5974099fad03680b40fa08d00e82b41ba09d05e83b419a11d15fffe59d96ed07e85b42f96fd0de863433903d0e687b435a1dd166887447a10cfde79b721b92d1765c6fcb651a3fcb8224ef6e6daaff148688a36894606be1a6fffdfb6fdf954d0fe88b465a24d10689b44ba2fd1a68c745ba30d1ae8db467a38d1cfffefe97f0d1de8df4ff973d20e9ab481aa9d4a6a0b4aba58d21e8eb453a14cffe7ab74dbbcd5f65c2feb63ba4bcb8a230f706dbaff948a88c36994686c21a8d22e5d3fff126bfbe8fb48da42d24e91f499a44d25e92349da4ad26e9b74afa56d69fffefeda4fcbae94f4b30b9d2f69734b5a61d28697f4b7a5dd316f974c1b95d32ee534c7bbad3265db015653a4c4b86250f6f6db2ff548888b36914646c01a7b115893fff94287b69a32f5a6bd3765ef4d9a6fd3869cf4e5a71d3a6ea3727a75d3cd8f622d641fffe5e34ed961cbe69eb4efa85d4b69f7503a78df36e9f507bbbd436e5b501bbdd43e5defb7620a354ac61f0f3f6c32f3542885b35113a4660177fffb69e9177f9d426a23515a89d45e5e7519a8dd4d6a5f533ba5d4aeea7757bcfddf526ffff97f6c3ea6eff7a9ed4e6a63543aaad56eab3557a9ddd56f037a1b97dd77527ae7bc1d57e60effd640a43cb4a234f616d42fbd46c87d362142c6a4199b1a590ffff956d47ea3b2bda92d51658f549aa3d586eb37a3ab8de9ef4ba95bd4eba594bfff638cc265fb54f960d4feabb567ab2d58eaff56bbc2deaefa7789d76dd6ee63b3fbd6d606662ff1644a464b46232f626d4afc146e87e36294306a619afffe59e237ab4c9feadb56f7ebd6aeaf3733ab9d60ef5f7c9beadfd752fa99d89ec444a7fff809cc36b0f33bac4d6c6f1b585ad9dce6b277b1d8adedf67b7cfd75dd8f53bb1bbf9d6b6616ffb642a444b4e238f636d52fc547087f36314346a819bcc3e627337ac8d62eb1b735ad4df6ffff7ddac7d6d6f677f7d9de07f6837ffdc8eee7fff311adccc5eb5f2c9ae0d6feeff5d3b9bdd7efaf7b5dc9df7f693b1fd7add87543bbbbfed75666b017657a4d4b96258f736dd300549088f36b14746c81abfffdecf019aebd506ba37d1aece076c03827c23e1276e7829d78df6762fb69db3ed97fff5b7addbee6b7af69bfdd76f003821c26e09719bbbddc7e1e7687b19d77e13f537b6dc51d78667301f656a4ccb7a256f726dcb00148e88e36a94706c61aaa4f7fff5e3b9dd77f097823afee1c6c57873c3ae14f72b87dda2ef076d7b6fddfef8ffff5edb27a35ebcb5fbbc3e0bf137851c3de3170ffbc5dcbedc768fb1dd79e3bf53fbe9c8cd89668301d654a4e4b8e254f716dc2ffd48c88d36a146c6c41a9d7fe55f605fffbcdec075c3b03de2ef1f82bc16dfe7733b9bde1ef9778fbebe07f036b2eff9af4ccf6c537e3fffd826c4f7b9c01e0d77dbbcbdceeddf69bb23d7cdd9754bc13c41d82e556f395e3a1549c6170eff6a32e353a881b33112a45e0137fffcb52c6597dd716c1b315c04e017063833d67e1df597ac9d63eb17587ac1d5feaf7ffe5a1639cc6667f837aeed83f13b8c7c78f0477cfbc9dcfedd7697b21d7be667547acdc8dd8b66b701b655a504b9225cf756de300d49489136c147c6cc1adbffe63b859c40fffefc3807999e036b8f8f7df9f05783fc19e20f0ff87bc3be1cf0de043fffc4fcd26cf32cdc43e15f1938f3c8ef05f7e3bcddd0ede769fb25d7deb4754fc43ccbd94e6beff5645a484b5623cf656d62fcd474881364143c6ac19dfffebd6c4348dd8bec23617c30e02f0bb85bc6be3570ab8d1c67e52f197947ca2e50d277fffb0ab11eb3399fb1bd9472478f9c69e29710b85fc1de046fcf7bdbc9dda6e7fc21ca6d8ce6c7007646a44cb5e23ef666d6afd147688236494406ae19efffeb3691d9a2d676c635e7af7d656c77639b20d8d6c8b655b2cd95ecff6a7b3dda8fffe9239a3d9f6cd363fb0cd7e6b9b5a5abdd546a4f4fda69d2a68ff455a15d0067afbf5c7dda966bb023658a4fcb9a25af746ddb00949289036b94786ca1acfffe6878fdc7ad90f1b3901800e40f1ffba3e4ef077837c97e25f24f923c8fe46f22ffff005c50cd86d0388bc82e47f1b7949e23f08f7f3bcfdd2edef6a3b27d7eeb4f553c9fccedaa669702565aa50cb9e25ef766deb01149689236c94806ce1aecb57fff3019b4d84f0cb623c47e29f243925c93e5f72f7979cbbe5d72e7971cb7e5b65a3fff9a7d92e6079a1b30e547253909c6fe2a7123867c1ee04efd37bfbcaddaee83c95cc1daae6cf003648a47cb5a23af646d5afc947288036394386aa19cb2cecc764dfffe2af17365bc5ae2cf1638afc56e37734b8e5cfae7cf3e39efcf6e7afffec8fb43dab6c7b99bcc0e54f25790dc71e2f7127869c1fe056fd77c1bcbddb6e87c99cfcd97663f02965ba514ba6260f776df301549889336d14846d01af9747fff355990d68ec37911c44e2ef88bca1e24f317987befe5ff2f7977cb9e5bf2d7ffe5b196ccd96ccb95dcd8da0f94b987e28f09f7fbbd3dd4edff6abb2bd80eb5f55bcc9d02dac66a702d65da524bae264f796e0301d49c89536e148c6d41b1fffed0b955cabda372c394fe3de4b789bc75e39f1c78dfc6de35f1a78cfc65e31f186d5f90fc97fffecbf959cc6f3079479a3e27f0977f7bd1dd3edf76a7b29d7feb57557c77cfbda26646fbd625a364ace1f4f416c42f3d42c85d35213ac664179d73ebef36bfffd7c6ceb66bb5edaeed736b7b5adacedb76d9b6bdb56da76d1b67db36653fffb60da4ece3647b0ed7ceb9359fabad52ea434f7a66d28e8f344fa12cfee7a3ccfc99db9e6eb00b649a49cb6a242f686d7afd947a88436594486b21a0fffd9332d3b10da3f2b7965e7cf337997cf3e63f3bf9dbcebe74f39f9cbce3e70f37fffec959b7d9b6dbb9fbcd5f347937c7de29f0a77efbd5dd5ee076afb2dd81eb6755fcf7cb1da465af027660a53cbba26af7c6e1b0294a289836f94986da1b4fffe64b97fcd3e4df317ca7e91f3c7a3fd1de8df467a2fd15e89f447a1fd0de85f427fff8e7c9dcc6f31f9ffe7af34f953c7fe2af0af7ffbd7dd6ee0f6b3b2fd82eb6f563d27cd6db866e3035661a544bbe26cf7d6e2302d4a4899370149c6dc1b5fffd15af93cdce6df36b667cede41f3af9d5ce9e74739f9cdce5e72738f9c5ce1e707fff68b7f1e80515f9afcc2e57f26390bc70e2df11b863c1ce03efcb7bbbc8dd9ee7bc79cecdb8e6db02b65ca51cbaa262f786dfb01949a89436d94886d21b0fffe6af32b9d3cd366e73779cfce767373999cbce567273919c7ce367173899c3ce17fff3799a8ccbe60b2db958ca1e4bb233904c77e36b18b8b0c4de21b0e385cc23e0cbc01cefda5674302f65ea52cbb2266f7a6e0b02149e89636e94906d61b2fffdfcb6bfd1be4e7467935d17e8b7457a29d13e897447a21d0fe877437a19d0be8560676dffffe7f73c79a9cc8e59f27b913c74e2ff12b86bc20e05efdb7c3bccddbee8bcfbd1adb2e6b2fe763aa40cb2221ef566ceaf9145687235c940068e18eda66d2ffffb62db0ed936e9b88dc3ee1b70bb84dc1ee0b703b80dbfedfb6fbb7cdbdffff6e5b63da76ce7649b0fd7d6b975a1abbd536a474f9a67d2968f7451a13cff67a7d21d01dc5674703165fa534bb6268f7b6e130254a089736f14946d81b3ffff3cba09d06e82f9fbda3ed0f67fb3bd9beccf65fb2bd93ec8f63fb1bd8bec4f61ffff9b3d18e6273bbd25e81f36795fc85e2df0c780fbdddd9ee276bfb35d85eb8756fdabd03dc4e753037662a54cbc226ef7e6e2b0314a689a37094a06de1b6da87fffd81b4dcc9faf7d79ebbf5d7ae7d71eb7f5b7ad7d69eb3f597ac7d61eaff576e33fffed4ccb6d3fd2be80f35f95bc83e2cf0bf80bbdbdd8ee1f6bbb33d84eb7f56bd7fd07dbbe6fb00f64ea4acb72246f6a6d8afe147e88636694506b61a2ce97fffdffefedc5fb4bdf7efaf7cfbe3defef6f7afbd3de7ef2f78fbc3ddfeeef76ffff381ed6f60edd7d2fe82f36f963c87e2ef0cf813bdfddaee2f6c3b37d86eb8f573df9d1cdc6e757039663a554bc6270f7f6e330354a889b37114a46e01b7fffede79bbd30e7874bba5bd2ce95f4aba53d28e93f49ba4bd24e91f48ba43d20e8fee3bfffd1de8473cf9bdcc9e5a727f915c75e30712f86dc21e066fdf7c5bcdddc6e8fd2dd31dbc66ff00d64da4a4b6e244f696d82fdd47c885366144c6b41a1ffff51fa8dd45ea2750fa85d41ea074ffa7dd3de9e74efa75d39e9c74dfa6dd35e9a7fffa65d1ee84f3d39bfccae5af283917c76e30f13386fc22e06efe37c7bceddcee93e01d48dc7e75b03b664a55cbca272f806e3b0394aa89c37194a86e21b8d9dfab3d57eaaffffaa3d4fea6f52fa93d47ea2f50fa83d3fe9ef4efa73d37e9af4cfbf7fffed3f5f6cdfd29e7ff357957c81e2bf0b7807bd9dd7ee176b7b31d83eb77567d53d2fdbb66f700964ba494b66240f676d72fd547888336514446b019fffffbafdd5ee9f747b9fdcdee5f727b8fdc5ee1f707b7fdbdeddf6e7b6fdb5ed9f6c7c07fffed7f617ab7d31e83f377967c89e2ff0d7817be1ddbee376c7b39d87eb97577dd9d33dbd670701164fa4b4b76248f6b6d92fe548088736714546b81a3
open Friedland.Binary.PivotSteps
def mask := geometric 7938 8220
def z0 : State := (groupRows 7938 60 (row 18 21 21 P) 137 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7938 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7938 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7938 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7938 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7938 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7938 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7938 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7938 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7938 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7938 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7938 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7938 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7938 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7938 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7938 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7938 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7938 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7938 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7938 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7938 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7938 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7938 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7938 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7938 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7938 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7938 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7938 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7938 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7938 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7938 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7938 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7938 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7938 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7938 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7938 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7938 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7938 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7938 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7938 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7938 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7938 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7938 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7938 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7938 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7938 mask 11 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7938 mask 11 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7938 mask 11 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7938 mask 11 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7938 mask 11 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7938 mask 11 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7938 mask 12 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7938 mask 12 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7938 mask 12 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7938 mask 12 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7938 mask 12 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7938 mask 12 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7938 mask 12 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7938 mask 12 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7938 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7938 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7938 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7938 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7938 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7938 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7938 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7938 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7938 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7938 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7938 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7938 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7938 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7938 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7938 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7938 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7938 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7938 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7938 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7938 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7938 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7938 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7938 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7938 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7938 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7938 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7938 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7938 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7938 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7938 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7938 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7938 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7938 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7938 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7938 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7938 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7938 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7938 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7938 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7938 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7938 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7938 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7938 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7938 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7938 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7938 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7938 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7938 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7938 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7938 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7938 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7938 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7938 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7938 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7938 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7938 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7938 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7938 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7938 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7938 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7938 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7938 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7938 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7938 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7938 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7938 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7938 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7938 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7938 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7938 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7938 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7938 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7938 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7938 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7938 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7938 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7938 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7938 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7938 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7938 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7938 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7938 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7938 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7938 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7938 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7938 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7938 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7938 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7938 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7938 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7938 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7938 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7938 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7938 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7938 mask 13 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7938 mask 13 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7938 mask 13 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7938 mask 13 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7938 mask 13 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7938 mask 13 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7938 mask 13 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7938 mask 13 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7938 mask 13 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7938 mask 13 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7938 mask 13 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7938 mask 13 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7938 mask 13 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7938 mask 13 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7938 mask 13 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7938 mask 13 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7938 mask 13 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7938 mask 13 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7938 mask 13 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7938 mask 13 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7938 mask 13 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7938 mask 13 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7938 mask 13 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7938 mask 13 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7938 mask 13 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7938 mask 13 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7938 mask 13 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7938 mask 13 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7938 mask 13 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7938 mask 13 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7938 mask 13 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7938 mask 13 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7938 mask 13 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7938 mask 13 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7938 mask 13 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7938 mask 13 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7938 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7938 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7938 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7938 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7938 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7938 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7938 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7938 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7938 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7938 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7938 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7938 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7938 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7938 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7938 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7938 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7938 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7938 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7938 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7938 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7938 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7938 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7938 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7938 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7938 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7938 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7938 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7938 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7938 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7938 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7938 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7938 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7938 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7938 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7938 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7938 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7938 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7938 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7938 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7938 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7938 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7938 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7938 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7938 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7938 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7938 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7938 mask 14 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7938 mask 14 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7938 mask 14 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7938 mask 14 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7938 mask 14 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7938 mask 14 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7938 mask 14 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7938 mask 14 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7938 mask 14 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7938 mask 14 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7938 mask 14 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7938 mask 14 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7938 mask 14 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7938 mask 14 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7938 mask 14 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7938 mask 14 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7938 mask 14 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7938 mask 14 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7938 mask 14 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7938 mask 14 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7938 mask 14 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7938 mask 14 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7938 mask 14 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7938 mask 14 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7938 mask 14 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7938 mask 14 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7938 mask 14 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7938 mask 14 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7938 mask 14 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7938 mask 14 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7938 mask 14 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7938 mask 14 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7938 mask 14 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7938 mask 14 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7938 mask 14 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7938 mask 14 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7938 mask 14 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7938 mask 14 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7938 mask 14 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7938 mask 14 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7938 mask 14 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7938 mask 14 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7938 mask 14 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7938 mask 14 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7938 mask 14 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7938 mask 14 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7938 mask 14 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7938 mask 14 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7938 mask 14 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7938 mask 14 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7938 mask 14 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7938 mask 14 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7938 mask 14 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7938 mask 14 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7938 mask 14 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7938 mask 14 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7938 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7938 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7938 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7938 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7938 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7938 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7938 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7938 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7938 mask 15 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7938 mask 15 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7938 mask 15 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7938 mask 15 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7938 mask 15 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7938 mask 15 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7938 mask 15 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7938 mask 15 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7938 mask 15 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7938 mask 15 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7938 mask 15 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7938 mask 15 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7938 mask 15 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7938 mask 15 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7938 mask 15 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7938 mask 15 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7938 mask 15 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7938 mask 15 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7938 mask 15 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7938 mask 15 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7938 mask 15 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7938 mask 15 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7938 mask 15 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7938 mask 15 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7938 mask 15 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7938 mask 15 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7938 mask 15 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7938 mask 15 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7938 mask 15 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7938 mask 15 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7938 mask 15 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7938 mask 15 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7938 mask 15 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7938 mask 15 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7938 mask 15 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7938 mask 15 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7938 mask 15 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7938 mask 15 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7938 mask 15 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7938 mask 15 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7938 mask 15 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7938 mask 15 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7938 mask 15 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7938 mask 15 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7938 mask 15 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7938 mask 15 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 7938 mask 15 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 7938 mask 15 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 7938 mask 15 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 7938 mask 15 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 7938 mask 15 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 7938 mask 15 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 7938 mask 15 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 7938 mask 15 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 7938 mask 16 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 7938 mask 16 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 7938 mask 16 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 7938 mask 16 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 7938 mask 16 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 7938 mask 16 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 7938 mask 16 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 7938 mask 16 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 7938 mask 16 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 7938 mask 16 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 7938 mask 16 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 7938 mask 16 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 7938 mask 16 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 7938 mask 16 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 7938 mask 16 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 7938 mask 16 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 7938 mask 16 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 7938 mask 16 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 7938 mask 16 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 7938 mask 16 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 7938 mask 16 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 7938 mask 16 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 7938 mask 16 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 7938 mask 16 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 7938 mask 16 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 7938 mask 16 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 7938 mask 16 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 7938 mask 16 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 7938 mask 16 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 7938 mask 16 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 7938 mask 16 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 7938 mask 16 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 7938 mask 16 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 7938 mask 16 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 7938 mask 16 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 7938 mask 16 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 7938 mask 16 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 7938 mask 16 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 7938 mask 16 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 7938 mask 16 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 7938 mask 16 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 7938 mask 16 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 7938 mask 16 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 7938 mask 16 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 7938 mask 17 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 7938 mask 17 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 7938 mask 17 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 7938 mask 17 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 7938 mask 17 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 7938 mask 17 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 7938 mask 17 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 7938 mask 17 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 7938 mask 17 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 7938 mask 17 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 7938 mask 17 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 7938 mask 17 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 7938 mask 17 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 7938 mask 17 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 7938 mask 17 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 7938 mask 17 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 7938 mask 17 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 7938 mask 17 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 7938 mask 17 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 7938 mask 17 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 7938 mask 17 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 7938 mask 17 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 7938 mask 17 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 7938 mask 17 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 7938 mask 17 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 7938 mask 17 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 7938 mask 17 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 7938 mask 17 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 7938 mask 17 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 7938 mask 17 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 7938 mask 17 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 7938 mask 17 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 7938 mask 17 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 7938 mask 17 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 7938 mask 17 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 7938 mask 17 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 7938 mask 18 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 7938 mask 18 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 7938 mask 18 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 7938 mask 18 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 7938 mask 18 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 7938 mask 18 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 7938 mask 18 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 7938 mask 18 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 7938 mask 18 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 7938 mask 18 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 7938 mask 18 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 7938 mask 18 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 7938 mask 18 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 7938 mask 18 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 7938 mask 18 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 7938 mask 18 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 7938 mask 18 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 7938 mask 18 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 7938 mask 18 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 7938 mask 18 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 7938 mask 18 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 7938 mask 18 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 7938 mask 18 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 7938 mask 18 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 7938 mask 18 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 7938 mask 18 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 7938 mask 18 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 7938 mask 18 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 7938 mask 18 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 7938 mask 18 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 7938 mask 19 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 7938 mask 19 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 7938 mask 19 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 7938 mask 19 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 7938 mask 19 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 7938 mask 19 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 7938 mask 19 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 7938 mask 19 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 7938 mask 19 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 7938 mask 19 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 7938 mask 19 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 7938 mask 19 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 7938 mask 19 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 7938 mask 19 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 7938 mask 19 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 7938 mask 19 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 7938 mask 19 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 7938 mask 19 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 7938 mask 19 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 7938 mask 19 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 7938 mask 19 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 7938 mask 19 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 7938 mask 19 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 7938 mask 19 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 7938 mask 19 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 7938 mask 19 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 7938 mask 19 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 7938 mask 19 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 7938 mask 20 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 7938 mask 20 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 7938 mask 20 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 7938 mask 20 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 7938 mask 20 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 7938 mask 20 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 7938 mask 20 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 7938 mask 20 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 7938 mask 20 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 7938 mask 20 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 7938 mask 20 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 7938 mask 20 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 7938 mask 20 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 7938 mask 20 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 7938 mask 20 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 7938 mask 20 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 7938 mask 20 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 7938 mask 20 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 7938 mask 20 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 7938 mask 20 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 7938 mask 20 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 7938 mask 20 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 7938 mask 21 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 7938 mask 21 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 7938 mask 21 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 7938 mask 21 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 7938 mask 21 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 7938 mask 21 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 7938 mask 21 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 7938 mask 21 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 7938 mask 21 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 7938 mask 21 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 7938 mask 21 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 7938 mask 21 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 7938 mask 21 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 7938 mask 21 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 7938 mask 21 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 7938 mask 21 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 7938 mask 21 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 7938 mask 21 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 7938 mask 21 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 7938 mask 21 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 7938 mask 22 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 7938 mask 22 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 7938 mask 22 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 7938 mask 22 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 7938 mask 22 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 7938 mask 22 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 7938 mask 22 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 7938 mask 22 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 7938 mask 22 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 7938 mask 22 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 7938 mask 22 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 7938 mask 22 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 7938 mask 22 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 7938 mask 22 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 7938 mask 22 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 7938 mask 22 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 7938 mask 23 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 7938 mask 23 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 7938 mask 23 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 7938 mask 23 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 7938 mask 23 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 7938 mask 23 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 7938 mask 23 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 7938 mask 23 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 7938 mask 23 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 7938 mask 23 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 7938 mask 23 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 7938 mask 23 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 7938 mask 23 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 7938 mask 23 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 7938 mask 23 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 7938 mask 23 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 7938 mask 24 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 7938 mask 24 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 7938 mask 24 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 7938 mask 24 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 7938 mask 24 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 7938 mask 24 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 7938 mask 24 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 7938 mask 24 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 7938 mask 24 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 7938 mask 24 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 7938 mask 24 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 7938 mask 24 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 7938 mask 24 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 7938 mask 24 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 7938 mask 25 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 7938 mask 25 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 7938 mask 25 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 7938 mask 25 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 7938 mask 25 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 7938 mask 25 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 7938 mask 25 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 7938 mask 25 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 7938 mask 25 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 7938 mask 25 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 7938 mask 26 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 7938 mask 26 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 7938 mask 26 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 7938 mask 26 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 7938 mask 26 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 7938 mask 26 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 7938 mask 26 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 7938 mask 26 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 7938 mask 26 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 7938 mask 26 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 7938 mask 26 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 7938 mask 26 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 7938 mask 27 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 7938 mask 27 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 7938 mask 27 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 7938 mask 27 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 7938 mask 27 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 7938 mask 27 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 7938 mask 27 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 7938 mask 27 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 7938 mask 28 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 7938 mask 28 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 7938 mask 28 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 7938 mask 28 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 7938 mask 28 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 7938 mask 28 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 7938 mask 28 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 7938 mask 28 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 7938 mask 28 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 7938 mask 28 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 7938 mask 29 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 7938 mask 29 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 7938 mask 29 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 7938 mask 29 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 7938 mask 29 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 7938 mask 29 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 7938 mask 30 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 7938 mask 30 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 7938 mask 30 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 7938 mask 30 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 7938 mask 30 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 7938 mask 30 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 7938 mask 30 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 7938 mask 30 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 7938 mask 31 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 7938 mask 31 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 7938 mask 31 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 7938 mask 31 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 7938 mask 31 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 7938 mask 31 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 7938 mask 32 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 7938 mask 32 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 7938 mask 32 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 7938 mask 32 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 7938 mask 32 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 7938 mask 32 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 7938 mask 33 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 7938 mask 33 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 7938 mask 33 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 7938 mask 33 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 7938 mask 34 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 7938 mask 34 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 7938 mask 34 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 7938 mask 34 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 7938 mask 34 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 7938 mask 34 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 7938 mask 35 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 7938 mask 35 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 7938 mask 35 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 7938 mask 35 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 7938 mask 36 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 7938 mask 36 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 7938 mask 36 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 7938 mask 36 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 7938 mask 37 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 7938 mask 37 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 7938 mask 37 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 7938 mask 37 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 7938 mask 38 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 7938 mask 38 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 7938 mask 39 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 7938 mask 39 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 7938 mask 39 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 7938 mask 39 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 7938 mask 40 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 7938 mask 40 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 7938 mask 41 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 7938 mask 41 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 7938 mask 41 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 7938 mask 41 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 7938 mask 42 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 7938 mask 42 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 7938 mask 43 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 7938 mask 43 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 7938 mask 44 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 7938 mask 44 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 7938 mask 45 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 7938 mask 45 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 7938 mask 46 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 7938 mask 46 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 7938 mask 47 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 7938 mask 47 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 7938 mask 48 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 7938 mask 48 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 7938 mask 49 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 7938 mask 49 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 7938 mask 50 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 7938 mask 50 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 7938 mask 52 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 7938 mask 52 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 7938 mask 53 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 7938 mask 53 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 7938 mask 55 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 7938 mask 55 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 7938 mask 57 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 7938 mask 57 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 7938 mask 59 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 7938 mask 59 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 7938 mask 61 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 7938 mask 61 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 7938 mask 63 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 7938 mask 63 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 7938 mask 66 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 7938 mask 66 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 7938 mask 69 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 7938 mask 69 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 7938 mask 73 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 7938 mask 73 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 7938 mask 78 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 7938 mask 78 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 7938 mask 83 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 7938 mask 83 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 7938 mask 90 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 7938 mask 90 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 7938 mask 98 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 7938 mask 98 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 7938 mask 109 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 7938 mask 109 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 7938 mask 125 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 7938 mask 125 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 7938 mask 149 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 7938 mask 149 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 7938 mask 195 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 7938 mask 195 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 7938 mask 291 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 7938 mask 291 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7938 mask 1 z367 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 18 21 21 137 P 8213 ops=true :=
  PivotSteps.verify_of_pass 18 21 21 137 P 8213 ops (by decide) (by decide)
    (PivotSteps.append 7938 mask 11 8202 z0 z1 step0 (PivotSteps.append 7938 mask 11 8191 z1 z2 step1 (PivotSteps.append 7938 mask 11 8180 z2 z3 step2 (PivotSteps.append 7938 mask 11 8169 z3 z4 step3 (PivotSteps.append 7938 mask 11 8158 z4 z5 step4 (PivotSteps.append 7938 mask 11 8147 z5 z6 step5 (PivotSteps.append 7938 mask 11 8136 z6 z7 step6 (PivotSteps.append 7938 mask 11 8125 z7 z8 step7 (PivotSteps.append 7938 mask 11 8114 z8 z9 step8 (PivotSteps.append 7938 mask 11 8103 z9 z10 step9 (PivotSteps.append 7938 mask 11 8092 z10 z11 step10 (PivotSteps.append 7938 mask 11 8081 z11 z12 step11 (PivotSteps.append 7938 mask 11 8070 z12 z13 step12 (PivotSteps.append 7938 mask 11 8059 z13 z14 step13 (PivotSteps.append 7938 mask 11 8048 z14 z15 step14 (PivotSteps.append 7938 mask 11 8037 z15 z16 step15 (PivotSteps.append 7938 mask 11 8026 z16 z17 step16 (PivotSteps.append 7938 mask 11 8015 z17 z18 step17 (PivotSteps.append 7938 mask 11 8004 z18 z19 step18 (PivotSteps.append 7938 mask 11 7993 z19 z20 step19 (PivotSteps.append 7938 mask 11 7982 z20 z21 step20 (PivotSteps.append 7938 mask 11 7971 z21 z22 step21 (PivotSteps.append 7938 mask 11 7960 z22 z23 step22 (PivotSteps.append 7938 mask 11 7949 z23 z24 step23 (PivotSteps.append 7938 mask 11 7938 z24 z25 step24 (PivotSteps.append 7938 mask 12 7926 z25 z26 step25 (PivotSteps.append 7938 mask 12 7914 z26 z27 step26 (PivotSteps.append 7938 mask 12 7902 z27 z28 step27 (PivotSteps.append 7938 mask 12 7890 z28 z29 step28 (PivotSteps.append 7938 mask 12 7878 z29 z30 step29 (PivotSteps.append 7938 mask 12 7866 z30 z31 step30 (PivotSteps.append 7938 mask 12 7854 z31 z32 step31 (PivotSteps.append 7938 mask 12 7842 z32 z33 step32 (PivotSteps.append 7938 mask 12 7830 z33 z34 step33 (PivotSteps.append 7938 mask 12 7818 z34 z35 step34 (PivotSteps.append 7938 mask 12 7806 z35 z36 step35 (PivotSteps.append 7938 mask 12 7794 z36 z37 step36 (PivotSteps.append 7938 mask 12 7782 z37 z38 step37 (PivotSteps.append 7938 mask 12 7770 z38 z39 step38 (PivotSteps.append 7938 mask 12 7758 z39 z40 step39 (PivotSteps.append 7938 mask 12 7746 z40 z41 step40 (PivotSteps.append 7938 mask 12 7734 z41 z42 step41 (PivotSteps.append 7938 mask 12 7722 z42 z43 step42 (PivotSteps.append 7938 mask 12 7710 z43 z44 step43 (PivotSteps.append 7938 mask 12 7698 z44 z45 step44 (PivotSteps.append 7938 mask 12 7686 z45 z46 step45 (PivotSteps.append 7938 mask 12 7674 z46 z47 step46 (PivotSteps.append 7938 mask 12 7662 z47 z48 step47 (PivotSteps.append 7938 mask 12 7650 z48 z49 step48 (PivotSteps.append 7938 mask 12 7638 z49 z50 step49 (PivotSteps.append 7938 mask 12 7626 z50 z51 step50 (PivotSteps.append 7938 mask 12 7614 z51 z52 step51 (PivotSteps.append 7938 mask 12 7602 z52 z53 step52 (PivotSteps.append 7938 mask 12 7590 z53 z54 step53 (PivotSteps.append 7938 mask 12 7578 z54 z55 step54 (PivotSteps.append 7938 mask 12 7566 z55 z56 step55 (PivotSteps.append 7938 mask 12 7554 z56 z57 step56 (PivotSteps.append 7938 mask 12 7542 z57 z58 step57 (PivotSteps.append 7938 mask 12 7530 z58 z59 step58 (PivotSteps.append 7938 mask 12 7518 z59 z60 step59 (PivotSteps.append 7938 mask 12 7506 z60 z61 step60 (PivotSteps.append 7938 mask 12 7494 z61 z62 step61 (PivotSteps.append 7938 mask 12 7482 z62 z63 step62 (PivotSteps.append 7938 mask 12 7470 z63 z64 step63 (PivotSteps.append 7938 mask 12 7458 z64 z65 step64 (PivotSteps.append 7938 mask 12 7446 z65 z66 step65 (PivotSteps.append 7938 mask 12 7434 z66 z67 step66 (PivotSteps.append 7938 mask 12 7422 z67 z68 step67 (PivotSteps.append 7938 mask 12 7410 z68 z69 step68 (PivotSteps.append 7938 mask 12 7398 z69 z70 step69 (PivotSteps.append 7938 mask 12 7386 z70 z71 step70 (PivotSteps.append 7938 mask 12 7374 z71 z72 step71 (PivotSteps.append 7938 mask 12 7362 z72 z73 step72 (PivotSteps.append 7938 mask 12 7350 z73 z74 step73 (PivotSteps.append 7938 mask 12 7338 z74 z75 step74 (PivotSteps.append 7938 mask 12 7326 z75 z76 step75 (PivotSteps.append 7938 mask 13 7313 z76 z77 step76 (PivotSteps.append 7938 mask 13 7300 z77 z78 step77 (PivotSteps.append 7938 mask 13 7287 z78 z79 step78 (PivotSteps.append 7938 mask 13 7274 z79 z80 step79 (PivotSteps.append 7938 mask 13 7261 z80 z81 step80 (PivotSteps.append 7938 mask 13 7248 z81 z82 step81 (PivotSteps.append 7938 mask 13 7235 z82 z83 step82 (PivotSteps.append 7938 mask 13 7222 z83 z84 step83 (PivotSteps.append 7938 mask 13 7209 z84 z85 step84 (PivotSteps.append 7938 mask 13 7196 z85 z86 step85 (PivotSteps.append 7938 mask 13 7183 z86 z87 step86 (PivotSteps.append 7938 mask 13 7170 z87 z88 step87 (PivotSteps.append 7938 mask 13 7157 z88 z89 step88 (PivotSteps.append 7938 mask 13 7144 z89 z90 step89 (PivotSteps.append 7938 mask 13 7131 z90 z91 step90 (PivotSteps.append 7938 mask 13 7118 z91 z92 step91 (PivotSteps.append 7938 mask 13 7105 z92 z93 step92 (PivotSteps.append 7938 mask 13 7092 z93 z94 step93 (PivotSteps.append 7938 mask 13 7079 z94 z95 step94 (PivotSteps.append 7938 mask 13 7066 z95 z96 step95 (PivotSteps.append 7938 mask 13 7053 z96 z97 step96 (PivotSteps.append 7938 mask 13 7040 z97 z98 step97 (PivotSteps.append 7938 mask 13 7027 z98 z99 step98 (PivotSteps.append 7938 mask 13 7014 z99 z100 step99 (PivotSteps.append 7938 mask 13 7001 z100 z101 step100 (PivotSteps.append 7938 mask 13 6988 z101 z102 step101 (PivotSteps.append 7938 mask 13 6975 z102 z103 step102 (PivotSteps.append 7938 mask 13 6962 z103 z104 step103 (PivotSteps.append 7938 mask 13 6949 z104 z105 step104 (PivotSteps.append 7938 mask 13 6936 z105 z106 step105 (PivotSteps.append 7938 mask 13 6923 z106 z107 step106 (PivotSteps.append 7938 mask 13 6910 z107 z108 step107 (PivotSteps.append 7938 mask 13 6897 z108 z109 step108 (PivotSteps.append 7938 mask 13 6884 z109 z110 step109 (PivotSteps.append 7938 mask 13 6871 z110 z111 step110 (PivotSteps.append 7938 mask 13 6858 z111 z112 step111 (PivotSteps.append 7938 mask 13 6845 z112 z113 step112 (PivotSteps.append 7938 mask 13 6832 z113 z114 step113 (PivotSteps.append 7938 mask 13 6819 z114 z115 step114 (PivotSteps.append 7938 mask 13 6806 z115 z116 step115 (PivotSteps.append 7938 mask 13 6793 z116 z117 step116 (PivotSteps.append 7938 mask 14 6779 z117 z118 step117 (PivotSteps.append 7938 mask 14 6765 z118 z119 step118 (PivotSteps.append 7938 mask 14 6751 z119 z120 step119 (PivotSteps.append 7938 mask 14 6737 z120 z121 step120 (PivotSteps.append 7938 mask 14 6723 z121 z122 step121 (PivotSteps.append 7938 mask 14 6709 z122 z123 step122 (PivotSteps.append 7938 mask 14 6695 z123 z124 step123 (PivotSteps.append 7938 mask 14 6681 z124 z125 step124 (PivotSteps.append 7938 mask 14 6667 z125 z126 step125 (PivotSteps.append 7938 mask 14 6653 z126 z127 step126 (PivotSteps.append 7938 mask 14 6639 z127 z128 step127 (PivotSteps.append 7938 mask 14 6625 z128 z129 step128 (PivotSteps.append 7938 mask 14 6611 z129 z130 step129 (PivotSteps.append 7938 mask 14 6597 z130 z131 step130 (PivotSteps.append 7938 mask 14 6583 z131 z132 step131 (PivotSteps.append 7938 mask 14 6569 z132 z133 step132 (PivotSteps.append 7938 mask 14 6555 z133 z134 step133 (PivotSteps.append 7938 mask 14 6541 z134 z135 step134 (PivotSteps.append 7938 mask 14 6527 z135 z136 step135 (PivotSteps.append 7938 mask 14 6513 z136 z137 step136 (PivotSteps.append 7938 mask 14 6499 z137 z138 step137 (PivotSteps.append 7938 mask 14 6485 z138 z139 step138 (PivotSteps.append 7938 mask 14 6471 z139 z140 step139 (PivotSteps.append 7938 mask 14 6457 z140 z141 step140 (PivotSteps.append 7938 mask 14 6443 z141 z142 step141 (PivotSteps.append 7938 mask 14 6429 z142 z143 step142 (PivotSteps.append 7938 mask 14 6415 z143 z144 step143 (PivotSteps.append 7938 mask 14 6401 z144 z145 step144 (PivotSteps.append 7938 mask 14 6387 z145 z146 step145 (PivotSteps.append 7938 mask 14 6373 z146 z147 step146 (PivotSteps.append 7938 mask 14 6359 z147 z148 step147 (PivotSteps.append 7938 mask 14 6345 z148 z149 step148 (PivotSteps.append 7938 mask 15 6330 z149 z150 step149 (PivotSteps.append 7938 mask 15 6315 z150 z151 step150 (PivotSteps.append 7938 mask 15 6300 z151 z152 step151 (PivotSteps.append 7938 mask 15 6285 z152 z153 step152 (PivotSteps.append 7938 mask 15 6270 z153 z154 step153 (PivotSteps.append 7938 mask 15 6255 z154 z155 step154 (PivotSteps.append 7938 mask 15 6240 z155 z156 step155 (PivotSteps.append 7938 mask 15 6225 z156 z157 step156 (PivotSteps.append 7938 mask 15 6210 z157 z158 step157 (PivotSteps.append 7938 mask 15 6195 z158 z159 step158 (PivotSteps.append 7938 mask 15 6180 z159 z160 step159 (PivotSteps.append 7938 mask 15 6165 z160 z161 step160 (PivotSteps.append 7938 mask 15 6150 z161 z162 step161 (PivotSteps.append 7938 mask 15 6135 z162 z163 step162 (PivotSteps.append 7938 mask 15 6120 z163 z164 step163 (PivotSteps.append 7938 mask 15 6105 z164 z165 step164 (PivotSteps.append 7938 mask 15 6090 z165 z166 step165 (PivotSteps.append 7938 mask 15 6075 z166 z167 step166 (PivotSteps.append 7938 mask 15 6060 z167 z168 step167 (PivotSteps.append 7938 mask 15 6045 z168 z169 step168 (PivotSteps.append 7938 mask 15 6030 z169 z170 step169 (PivotSteps.append 7938 mask 15 6015 z170 z171 step170 (PivotSteps.append 7938 mask 15 6000 z171 z172 step171 (PivotSteps.append 7938 mask 15 5985 z172 z173 step172 (PivotSteps.append 7938 mask 15 5970 z173 z174 step173 (PivotSteps.append 7938 mask 15 5955 z174 z175 step174 (PivotSteps.append 7938 mask 15 5940 z175 z176 step175 (PivotSteps.append 7938 mask 16 5924 z176 z177 step176 (PivotSteps.append 7938 mask 16 5908 z177 z178 step177 (PivotSteps.append 7938 mask 16 5892 z178 z179 step178 (PivotSteps.append 7938 mask 16 5876 z179 z180 step179 (PivotSteps.append 7938 mask 16 5860 z180 z181 step180 (PivotSteps.append 7938 mask 16 5844 z181 z182 step181 (PivotSteps.append 7938 mask 16 5828 z182 z183 step182 (PivotSteps.append 7938 mask 16 5812 z183 z184 step183 (PivotSteps.append 7938 mask 16 5796 z184 z185 step184 (PivotSteps.append 7938 mask 16 5780 z185 z186 step185 (PivotSteps.append 7938 mask 16 5764 z186 z187 step186 (PivotSteps.append 7938 mask 16 5748 z187 z188 step187 (PivotSteps.append 7938 mask 16 5732 z188 z189 step188 (PivotSteps.append 7938 mask 16 5716 z189 z190 step189 (PivotSteps.append 7938 mask 16 5700 z190 z191 step190 (PivotSteps.append 7938 mask 16 5684 z191 z192 step191 (PivotSteps.append 7938 mask 16 5668 z192 z193 step192 (PivotSteps.append 7938 mask 16 5652 z193 z194 step193 (PivotSteps.append 7938 mask 16 5636 z194 z195 step194 (PivotSteps.append 7938 mask 16 5620 z195 z196 step195 (PivotSteps.append 7938 mask 16 5604 z196 z197 step196 (PivotSteps.append 7938 mask 16 5588 z197 z198 step197 (PivotSteps.append 7938 mask 17 5571 z198 z199 step198 (PivotSteps.append 7938 mask 17 5554 z199 z200 step199 (PivotSteps.append 7938 mask 17 5537 z200 z201 step200 (PivotSteps.append 7938 mask 17 5520 z201 z202 step201 (PivotSteps.append 7938 mask 17 5503 z202 z203 step202 (PivotSteps.append 7938 mask 17 5486 z203 z204 step203 (PivotSteps.append 7938 mask 17 5469 z204 z205 step204 (PivotSteps.append 7938 mask 17 5452 z205 z206 step205 (PivotSteps.append 7938 mask 17 5435 z206 z207 step206 (PivotSteps.append 7938 mask 17 5418 z207 z208 step207 (PivotSteps.append 7938 mask 17 5401 z208 z209 step208 (PivotSteps.append 7938 mask 17 5384 z209 z210 step209 (PivotSteps.append 7938 mask 17 5367 z210 z211 step210 (PivotSteps.append 7938 mask 17 5350 z211 z212 step211 (PivotSteps.append 7938 mask 17 5333 z212 z213 step212 (PivotSteps.append 7938 mask 17 5316 z213 z214 step213 (PivotSteps.append 7938 mask 17 5299 z214 z215 step214 (PivotSteps.append 7938 mask 17 5282 z215 z216 step215 (PivotSteps.append 7938 mask 18 5264 z216 z217 step216 (PivotSteps.append 7938 mask 18 5246 z217 z218 step217 (PivotSteps.append 7938 mask 18 5228 z218 z219 step218 (PivotSteps.append 7938 mask 18 5210 z219 z220 step219 (PivotSteps.append 7938 mask 18 5192 z220 z221 step220 (PivotSteps.append 7938 mask 18 5174 z221 z222 step221 (PivotSteps.append 7938 mask 18 5156 z222 z223 step222 (PivotSteps.append 7938 mask 18 5138 z223 z224 step223 (PivotSteps.append 7938 mask 18 5120 z224 z225 step224 (PivotSteps.append 7938 mask 18 5102 z225 z226 step225 (PivotSteps.append 7938 mask 18 5084 z226 z227 step226 (PivotSteps.append 7938 mask 18 5066 z227 z228 step227 (PivotSteps.append 7938 mask 18 5048 z228 z229 step228 (PivotSteps.append 7938 mask 18 5030 z229 z230 step229 (PivotSteps.append 7938 mask 18 5012 z230 z231 step230 (PivotSteps.append 7938 mask 19 4993 z231 z232 step231 (PivotSteps.append 7938 mask 19 4974 z232 z233 step232 (PivotSteps.append 7938 mask 19 4955 z233 z234 step233 (PivotSteps.append 7938 mask 19 4936 z234 z235 step234 (PivotSteps.append 7938 mask 19 4917 z235 z236 step235 (PivotSteps.append 7938 mask 19 4898 z236 z237 step236 (PivotSteps.append 7938 mask 19 4879 z237 z238 step237 (PivotSteps.append 7938 mask 19 4860 z238 z239 step238 (PivotSteps.append 7938 mask 19 4841 z239 z240 step239 (PivotSteps.append 7938 mask 19 4822 z240 z241 step240 (PivotSteps.append 7938 mask 19 4803 z241 z242 step241 (PivotSteps.append 7938 mask 19 4784 z242 z243 step242 (PivotSteps.append 7938 mask 19 4765 z243 z244 step243 (PivotSteps.append 7938 mask 19 4746 z244 z245 step244 (PivotSteps.append 7938 mask 20 4726 z245 z246 step245 (PivotSteps.append 7938 mask 20 4706 z246 z247 step246 (PivotSteps.append 7938 mask 20 4686 z247 z248 step247 (PivotSteps.append 7938 mask 20 4666 z248 z249 step248 (PivotSteps.append 7938 mask 20 4646 z249 z250 step249 (PivotSteps.append 7938 mask 20 4626 z250 z251 step250 (PivotSteps.append 7938 mask 20 4606 z251 z252 step251 (PivotSteps.append 7938 mask 20 4586 z252 z253 step252 (PivotSteps.append 7938 mask 20 4566 z253 z254 step253 (PivotSteps.append 7938 mask 20 4546 z254 z255 step254 (PivotSteps.append 7938 mask 20 4526 z255 z256 step255 (PivotSteps.append 7938 mask 21 4505 z256 z257 step256 (PivotSteps.append 7938 mask 21 4484 z257 z258 step257 (PivotSteps.append 7938 mask 21 4463 z258 z259 step258 (PivotSteps.append 7938 mask 21 4442 z259 z260 step259 (PivotSteps.append 7938 mask 21 4421 z260 z261 step260 (PivotSteps.append 7938 mask 21 4400 z261 z262 step261 (PivotSteps.append 7938 mask 21 4379 z262 z263 step262 (PivotSteps.append 7938 mask 21 4358 z263 z264 step263 (PivotSteps.append 7938 mask 21 4337 z264 z265 step264 (PivotSteps.append 7938 mask 21 4316 z265 z266 step265 (PivotSteps.append 7938 mask 22 4294 z266 z267 step266 (PivotSteps.append 7938 mask 22 4272 z267 z268 step267 (PivotSteps.append 7938 mask 22 4250 z268 z269 step268 (PivotSteps.append 7938 mask 22 4228 z269 z270 step269 (PivotSteps.append 7938 mask 22 4206 z270 z271 step270 (PivotSteps.append 7938 mask 22 4184 z271 z272 step271 (PivotSteps.append 7938 mask 22 4162 z272 z273 step272 (PivotSteps.append 7938 mask 22 4140 z273 z274 step273 (PivotSteps.append 7938 mask 23 4117 z274 z275 step274 (PivotSteps.append 7938 mask 23 4094 z275 z276 step275 (PivotSteps.append 7938 mask 23 4071 z276 z277 step276 (PivotSteps.append 7938 mask 23 4048 z277 z278 step277 (PivotSteps.append 7938 mask 23 4025 z278 z279 step278 (PivotSteps.append 7938 mask 23 4002 z279 z280 step279 (PivotSteps.append 7938 mask 23 3979 z280 z281 step280 (PivotSteps.append 7938 mask 23 3956 z281 z282 step281 (PivotSteps.append 7938 mask 24 3932 z282 z283 step282 (PivotSteps.append 7938 mask 24 3908 z283 z284 step283 (PivotSteps.append 7938 mask 24 3884 z284 z285 step284 (PivotSteps.append 7938 mask 24 3860 z285 z286 step285 (PivotSteps.append 7938 mask 24 3836 z286 z287 step286 (PivotSteps.append 7938 mask 24 3812 z287 z288 step287 (PivotSteps.append 7938 mask 24 3788 z288 z289 step288 (PivotSteps.append 7938 mask 25 3763 z289 z290 step289 (PivotSteps.append 7938 mask 25 3738 z290 z291 step290 (PivotSteps.append 7938 mask 25 3713 z291 z292 step291 (PivotSteps.append 7938 mask 25 3688 z292 z293 step292 (PivotSteps.append 7938 mask 25 3663 z293 z294 step293 (PivotSteps.append 7938 mask 26 3637 z294 z295 step294 (PivotSteps.append 7938 mask 26 3611 z295 z296 step295 (PivotSteps.append 7938 mask 26 3585 z296 z297 step296 (PivotSteps.append 7938 mask 26 3559 z297 z298 step297 (PivotSteps.append 7938 mask 26 3533 z298 z299 step298 (PivotSteps.append 7938 mask 26 3507 z299 z300 step299 (PivotSteps.append 7938 mask 27 3480 z300 z301 step300 (PivotSteps.append 7938 mask 27 3453 z301 z302 step301 (PivotSteps.append 7938 mask 27 3426 z302 z303 step302 (PivotSteps.append 7938 mask 27 3399 z303 z304 step303 (PivotSteps.append 7938 mask 28 3371 z304 z305 step304 (PivotSteps.append 7938 mask 28 3343 z305 z306 step305 (PivotSteps.append 7938 mask 28 3315 z306 z307 step306 (PivotSteps.append 7938 mask 28 3287 z307 z308 step307 (PivotSteps.append 7938 mask 28 3259 z308 z309 step308 (PivotSteps.append 7938 mask 29 3230 z309 z310 step309 (PivotSteps.append 7938 mask 29 3201 z310 z311 step310 (PivotSteps.append 7938 mask 29 3172 z311 z312 step311 (PivotSteps.append 7938 mask 30 3142 z312 z313 step312 (PivotSteps.append 7938 mask 30 3112 z313 z314 step313 (PivotSteps.append 7938 mask 30 3082 z314 z315 step314 (PivotSteps.append 7938 mask 30 3052 z315 z316 step315 (PivotSteps.append 7938 mask 31 3021 z316 z317 step316 (PivotSteps.append 7938 mask 31 2990 z317 z318 step317 (PivotSteps.append 7938 mask 31 2959 z318 z319 step318 (PivotSteps.append 7938 mask 32 2927 z319 z320 step319 (PivotSteps.append 7938 mask 32 2895 z320 z321 step320 (PivotSteps.append 7938 mask 32 2863 z321 z322 step321 (PivotSteps.append 7938 mask 33 2830 z322 z323 step322 (PivotSteps.append 7938 mask 33 2797 z323 z324 step323 (PivotSteps.append 7938 mask 34 2763 z324 z325 step324 (PivotSteps.append 7938 mask 34 2729 z325 z326 step325 (PivotSteps.append 7938 mask 34 2695 z326 z327 step326 (PivotSteps.append 7938 mask 35 2660 z327 z328 step327 (PivotSteps.append 7938 mask 35 2625 z328 z329 step328 (PivotSteps.append 7938 mask 36 2589 z329 z330 step329 (PivotSteps.append 7938 mask 36 2553 z330 z331 step330 (PivotSteps.append 7938 mask 37 2516 z331 z332 step331 (PivotSteps.append 7938 mask 37 2479 z332 z333 step332 (PivotSteps.append 7938 mask 38 2441 z333 z334 step333 (PivotSteps.append 7938 mask 39 2402 z334 z335 step334 (PivotSteps.append 7938 mask 39 2363 z335 z336 step335 (PivotSteps.append 7938 mask 40 2323 z336 z337 step336 (PivotSteps.append 7938 mask 41 2282 z337 z338 step337 (PivotSteps.append 7938 mask 41 2241 z338 z339 step338 (PivotSteps.append 7938 mask 42 2199 z339 z340 step339 (PivotSteps.append 7938 mask 43 2156 z340 z341 step340 (PivotSteps.append 7938 mask 44 2112 z341 z342 step341 (PivotSteps.append 7938 mask 45 2067 z342 z343 step342 (PivotSteps.append 7938 mask 46 2021 z343 z344 step343 (PivotSteps.append 7938 mask 47 1974 z344 z345 step344 (PivotSteps.append 7938 mask 48 1926 z345 z346 step345 (PivotSteps.append 7938 mask 49 1877 z346 z347 step346 (PivotSteps.append 7938 mask 50 1827 z347 z348 step347 (PivotSteps.append 7938 mask 52 1775 z348 z349 step348 (PivotSteps.append 7938 mask 53 1722 z349 z350 step349 (PivotSteps.append 7938 mask 55 1667 z350 z351 step350 (PivotSteps.append 7938 mask 57 1610 z351 z352 step351 (PivotSteps.append 7938 mask 59 1551 z352 z353 step352 (PivotSteps.append 7938 mask 61 1490 z353 z354 step353 (PivotSteps.append 7938 mask 63 1427 z354 z355 step354 (PivotSteps.append 7938 mask 66 1361 z355 z356 step355 (PivotSteps.append 7938 mask 69 1292 z356 z357 step356 (PivotSteps.append 7938 mask 73 1219 z357 z358 step357 (PivotSteps.append 7938 mask 78 1141 z358 z359 step358 (PivotSteps.append 7938 mask 83 1058 z359 z360 step359 (PivotSteps.append 7938 mask 90 968 z360 z361 step360 (PivotSteps.append 7938 mask 98 870 z361 z362 step361 (PivotSteps.append 7938 mask 109 761 z362 z363 step362 (PivotSteps.append 7938 mask 125 636 z363 z364 step363 (PivotSteps.append 7938 mask 149 487 z364 z365 step364 (PivotSteps.append 7938 mask 195 292 z365 z366 step365 (PivotSteps.append 7938 mask 291 1 z366 z367 step366 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7938

namespace Friedland.Binary.Ex6400
def P : Array Point := #[(55341,403959,794773),(58344,441002,42451),(16969,1012364,536111),(31846,424605,962839),(51368,870164,318047),(63426,499749,375442),(38233,934974,952226),(14316,529203,146040),(18471,146535,792519),(6215,648407,838235),(16418,1035217,953939),(34903,1030526,739427),(53099,631141,945990),(9632,325214,103561),(47831,77325,942501),(55737,717210,346237),(30943,587008,105593),(23187,455263,331557),(40036,671533,957362),(13401,1013561,579364),(31262,464198,907344),(34168,273146,65305),(52759,963081,575353),(60031,14724,97803),(47167,880900,418197),(46548,864913,823183),(43789,655639,1199),(40102,517554,868288),(56860,349318,255760),(47860,341002,737823),(57048,66044,200349),(60098,595079,232474),(15638,842369,1014540),(9339,842195,569367),(29359,95647,84354),(65092,335602,917596),(33289,1046450,978148),(32066,114356,316090),(36128,305231,740884),(8180,574034,348915),(53377,967049,566529),(13318,1010658,838261),(39531,573813,616162),(18852,466605,96084),(39079,836696,403599),(20778,603614,253868),(19028,192801,198592),(53836,195801,34575),(40159,1028968,688558),(17044,499679,72442),(5887,711694,794406),(8535,919361,156815),(60515,40519,883384),(5260,941803,733294),(60496,869648,566861),(44794,410304,878566),(46222,550056,289024),(34197,851055,246942),(55672,225655,938517),(44531,618452,865352),(62244,439798,607855),(18037,472450,516587),(43270,672344,1044653),(45890,961483,1030185),(51992,374728,86375),(21255,642550,120953),(31880,615593,660758),(21973,886129,199627),(15928,16997,767023),(17763,122825,739596),(14449,390134,833181),(11173,348690,446831),(53472,65214,105495),(51323,153468,896871),(45723,229401,47432),(53551,601743,665014),(59639,982013,560148),(39464,713650,77592),(1750,130489,665846),(12355,635792,870409),(37746,125510,410213),(5999,388120,874350),(64260,121684,38160),(39683,22688,204044),(62983,1017845,193958),(47063,129914,502513),(13801,762478,839644),(4004,982484,712348),(1494,570673,446294),(40672,106431,876508),(17035,73405,231557),(4717,678351,315686),(22957,457252,189078),(4001,528102,489823),(2581,625460,105824),(45831,1036240,410283),(13065,272770,375973),(59271,767137,493058),(54941,946135,963099),(37341,177655,731589),(44083,213296,1013500),(50289,60871,826958),(44316,165894,886492),(10614,358941,555194),(16430,122907,625782),(60387,463800,697939),(11457,13846,494536),(44649,429817,943822),(37298,917300,533306),(60131,326575,680457),(23407,407521,878352),(43098,263122,160865),(36740,724381,13041),(30013,777598,82915),(22015,774915,47917),(35673,294528,141388),(15738,799190,999429),(31578,369336,639774),(18867,706115,376650)]
def ops : ℕ := 0x800c00a0000038008010009003001001400b006803002000f0070044028012009806002a01600b8068036019fff807004e01e00f8074044020012808404602a014809004c02b01600a005a02f0177ffc06003101900cc06803701c80d807603501e00e007403d01f010407e040022010c0840450250118090049023812c09804d027014009e052fff81440a605402a815c0ac05902c01740b805b02f01680be06503081800cc063fff81900c406803381a40d406f03581b00da06e03881d40e407403801cc0f207603e81dc0f007b03e02080fe07e040021410207a0430220106089042021fffe08a046022c11c090046824411e092049825812809504c825c13a09a04c7ffc1380a104f026c14409f053828014c0a305202b41500aa05482941560ac05782b81600b305902d01620b505c82dc16c0ba05d82f01700bd05f82f81820c0fff83081860c4063032018a0cb067031c1940c9066833c1980d0fff83441a60d406b83481b20d806d03581aa0db06f03701be0dd07003881c20e407183941cc0e907403c41ce0eb07603a81dc0ed07783c81ee0f007c03e81e7fff07e03d81e80f507c83ec1fc0fd08004041fe103081041420c108fff841020e109085842821c10c086843c22011208c045c22211d08d844c23211508d047823819008f86443281920c9865432c1990cd06603381200cd865c33c1a20ce867fffe1a10d0069034a1a30d3069c3501a90d586a83581adfff86c035c1b50d786c83681b30d886d836e1ba0dc86ec3781bd0dc06f83841c30e286fc38c1c40e0872038e1c00e4872c3981d00e6872839c1210e78747ffe1d20ea87503ac1d70ec874c3b01da0ef876c3ba1dc0f0078c3c21de0f37ffc3c81e50f107a03ce1eb0f487b03de1ee0f807a83e61f10f907b43e81f60fb87d43f21f80fd07ec3fc1fc0fe88084001ff1018810402122fff881440e208103082441420b108883041a20e109884042420f10a885c43e21810b7ffc42821a10c886c43821d10f0888442220112889844622411388a045622911608bc45422d11708c446023511908d846623411d88dc470123fff88e847823d12088f847223f120090c488245123891849024b124890849424c126fffc49e24e12909504a025112989604ac25c12b89684aa25b13189644ba25f12f09804c426413509844cc26713409ac4ca26913609cc4dc125fff89c44da26f13909c04e827513b89d84f027c13d09ec4fc27f13e8a04500279fff8a0c5042861428a1c5102891420a3452228b1450a3c52028c1498a505242951470a6052e29c14d8a7453429e14f8a585322a01510a84546127fff8a9c54a2a81558ab45522aa1580ab05662b11578ab856a3201590c9456e3241917ffc6423231930ca064e3291958cb865832a1968cbc6683301988ccc67033219b0ce866e33919d8cd467a33e19e0d0468033f1a10d105681241a2fffc68c3481a50d0c68e3491a60d3469634f1aa8d386a03511a90d506a63591ad0d586ae3581ae8d7fffe35b1ae0d786ca3631b00d846c43681b50d906d83661b38dac6d236d1b70dc06e23731b78dd06e43751bc0ddc54c116fff8dd86f237b1be0de86fa37f1c00df87043831c08e1070a38b1c30e2070e3891c6fffc71438c1c80e3c7263971c70e487223941ca8e587343981cc8e7873a39b1cf8e707403a21d28e907423a31d30ea074e3aa1d48eac570128fff8eb075a3ae1d80ebc7683b11d90ed87783b31da8ee076e3bf1dc8eec7743bd1df0f0078bfff1e08f087883c71e48f187863cb1e40f3079a3ca1e70f3c7a03d11ea8f487ac3d41e98f5c7b03d91ed0f707b63dd1ef0f7c57812cfff8f807c43e31f08f947c83e71f88fa07cc3ea1f58fb47dc3e91f60fbc7e03f31f97ffc7e83f51fc8ff07ec4001fd8fe07ee3fd1fd100c7fe3fe2011010802406202901c81040e205102481640c209103481e41020a105456c126fff905c822416209906083241a20e907083641e210108483e425211909884442721210a3ffe42921510ac85842d21710bc86043221990e486e43121a90e086c43a21d910487a43c21f910088643e222110888e446222912057a12dfff92c49604b325912d89684b825a92dc9724bb25d12f097a4be26413009824c2261931897e4c4fff931c9924cc262932c9a24cd265133c9a44d326813509aa4d726713649ac4db26c13689c04de26e13849c44df271912857412afff93909ba4e727513989d04e527713bc9e04e927613cc9d64ed27893c89e84f527b93dbffe4fa27c13e49f64fc27e93fc9fc5062801404a045052819410a1250b284141ca1e50c2851454a2450d2881438a2251328a113c57e12ffff9464a2c51828b9468a3c51d28e146ca4251f2901488a545232921494a4e52629414afffe52c29714bca5252d29894c8a6653529814d0a7053b29b14dca7453d29e14e4a7e53e2a19500a825422a21514a8c5472a51144582131fff9524a9054c2a5953ca9a54e2a81548aa85512a99564aac5582ab9554ab855afff956caba55e2af9580ac45642b39594acc5612b4158cad256a2b715acad856d2b795c8ae05742ba95ccaee5762bc15c4afa57a2bd91485841322bcfffcafe5802be1608b065812bf1610b0c5852c41624b1858b2c5161cb1a58ffff9640b1c5912c99648b285952cb9660b385962cc9668b3e59d2cd9678b405a12d1168cb505a42d296c0b4e5a62d516acb5a5a92d8913057c12e2d7fffcb5c5b32d916b0b685b92da96d8b6e5b82de16ecb745be2df9704b865c52defffcb805c72e11724b905c62e59734b945cc2e71740ba25cf2ea9750ba45d32ee9758bb05da2ee175cbbc5df2f09788c846412f19134586133321fffcc80644325191cc9064b3229924c9a6463279930ca064e3289948ca6655fff9950cac65732c9968cb665832e1974cbe6633301978cc26653311990ccc66733419accd466933619b4cdc67033799c4ce46742f2914c58a13533999d4ceffff33b19e0cf267b33e19f4cfc67f34119e8d006813419a10d0c685fff9a20d126873461a28d1c68f3459a34d206963489a48d2869334b9a54d3069934d1a6cd406a13511a74d386a33521a78d4a6a62f0114058013022afffcd3e6a93541a9cd546ab3569ab8d606af3589ab0d686b53599ae0d6c6bafff9138d766b935e1adcd7a6be3591afcd806c43609b08d8a6c63639b28d866c83649b34d986cb3681b38d9e6d13699b48dac6d42f2115058813436c9b6bffe6dc36a9b5cdb06db36e9b7cdbc6e03709b88dc66e43739b94dcc6e8375fffcdda6e93751bc8dd86ee3781bbcde26f43799bd8dee6f537c1be4df46fb37f1bf4df86ff3801c0ce047013821c18e127072f3915c58e137382fffce1070a3859c38e2270c3869c48e1e71338b1c40e2e71438a9c64e3071afff9c6ce3871d3901c78e3e7223919c90e427273931c94e5272a3959cb8e5072c3999cb4e6072f3989cc8e6873539b1cdce7073d2f4116059013839d1ce7ffe74039d9cf8e7e74139e1d0ce887423a49d18e8e7453a51d30e9074b3a69d38ea1fff3a79d44eaa7523ab9d64ea67563ac1d70eb675d3ad1d80ebc75f3b11d8cec276c3b21d9cecc7653b51db4ed076e2f49164592139fff9dd0ede7703ba9dc4eee7723bc9dccef07d53e81f44fac7d23e99f68fb27d83ea1f78faffff3ed9f80fba7dc3f21f7cfc27e23f19f98fd27e53f41fc0fd47eb3f79f9cfe47f13f61fb4fec7f43fb9fb8ffa77b2f5916c59613b3f9fffcfea7f83fc9ff0ffc7fa3fd9ffd000801401201d008803404a015016808fffa03900c814405203d018811409205502680d408205d03081640d206d03281f40ea07904082640e208504482541220a104e7762f3115858c136fffa08d05682c416a0a905282e41920cd05e83041c20c506e83641a20e9072835fffa0ed07883d41f210108283f4212115086844424a119090847425212d09884d427a1390a885142ba1410a485542d214d0ba7802f811805a0140fffa1610ac85b42e21650c485e430217d0c6861432a1910cc867435a1a10da869fffa1a90de86c43721c90e287343b21d50e087a43ba1ed0e887843e21f50fe87943f22011048814432211110889442a21d11477a2f5116859413a445fffd10688c446a23911e89744a2241122893449225513089e44b226513489c44da27513ffff450a2811448a345222b51508a6452a29d1528ab45522b115e8b145822c915c8b4459a2d916e8b845aa2f517477d2f6917459a13d45e22e7ffe8bb460a2f91808c2463a2fd18a8c4461a3191948c9465a3311908cffffa33519c8d046a23451a48d346aa35d1b08d646e23691ba8d946fa3791c08e146da38d1cc8e247423a51ce8e5475a3b91d477e2f7117859c13e47923b7ffe8ec477a3cd1ea8f147823fd1ec8f447ba3e91f08fc480a4011fa8fe481a4092089094837ffd20e960482a4292109624b0a58d2c89664b2a59d2d49694b6a5ad2d896e4b425c52de9744bb25c11f27692ec91245721294baa5dd2e4978fffa5e92f897b4b9a5e52fc9824c0a5f530097f4c2260d30e98a4c2a619311fff4c6a62d3189894c7263d3229904cb26493269954cba6513309994cd268133699c4cfa67534499e4d2268d21a7812f891845a2141fffa68534c9a54d426a534e9ab4d526b135a9ae4d8a6c135e9b84d926cd3689b54dbfffd3749b94db26f53769bf4de270137c9c44e1270538a9c84e3a7193869ca4e6a72d3989ce4e7a7253a09d44e9274d2247822f911885a41424eafffd3b09d14eb275d3b29de4efa76d3b49dc4f027753c29e24f2278d3ca9e64f5a79d3d3fff4f427b53e09ea4f727b13de9f44f927c53e69f54fca7dd3f09f64fda7f53f49fc4ff27fd406a0a500a8012227832f9918c5a6143fffa809408a05503281d410a0e505a82541ea0c506a85d424a135082859428a18fffa855422a1950d286d43aa1e50e287d440a21511288d448a27512a8a944ca28514a8ad458a2d51728c5466a36517a8d12167842fa11905a8144fffa8c146aa3751ca8c9474a3851da8f147ea3d51f2909480a48522290d482a455262919495fff525a93948ea49526a93d4a2a5252829514aea5552b294d4b0a5a52e296d4bca5953029854baa5f532299522e7872fb919c5ae147533a9994d5fff53629a14dea6b534a9b54e4a6e538a9c14e6a7553b29dd4f6a78fffa9e5502a7c53d29f9504a8053faa0d508a7d5432a15510a895462a2951ca8f543aa45520a9254aaa59526a9754caa512207862fb11985ac146fffaa6151aa9b54d2bc153aaa15502a8d5e2af45792a895eeaf357aabf15f0afbfffabd95f4af957f2bf5600b015812c0d5feb06583ac11610b055872c2d612b0d5862c2961eb10588ac4d624b1458caa952267852fa91945aa145fffac5962ab1758c2c69636b2758e2c7563cb1f5902ca1646b21594ac8964ab2afffac9965ab2b5982cb9664b245962cd565eb33598acdd668b3c59b2ce9676b3859eace567eb3e5a02d0d688b415a2aa9922878c2fe11b05b814c5a12d1968eb49fffad21694b515a5ad316a4b4e5a82d3d6a6b4d5aa2d596aab575ac2d67ffeb5a5adad716bab5e5b0ad7d6c0b625b22d956c6b665b3ada16d2b6b5b52db56d8b705b72dcd6eeb715b92a9122c7882fc11a05b0148fffadbd6eab785bcadd16ecb7a5c0adf96f6b7d5bfadf1700b835c22e0970ab875c32e23ffeb8a5c5ae3171ab905c4ae4571cb8f5c92e4d728b975caae59736b985ce2e6573cb9f5cd2e89742ba35ceaa9d24879430211d05c815454f2e95741fff5d22e99752bac5d3aea9756ba85d6aeb975ebb05d92ecd768bb75562ed5772bb8fffaec576cbbc5dd2eed77ebbd5df2f01784bc15e22f1578ebc65e4af21786bcd5e52f31796bd15e72a7121877c2f6117059813c5e7fffd7a0bd25ea2f4d7acbd55ebaf657b4bd85edaf757b8bdf5ef2f817c2be35f2fffd7c4bea5f22f9d7ccbe95f5afb57d0bee5f82fcd7d8bf15f7afd97e4bfa5fa2fdd7eabf85fcaff57f6bfc5ffaaa52327892fc91a45b2149fffb0017fcc02603b00d80cc01605302581ac08605b03981ec106063049822c1360a7ffd82ac1760c306582cc1d60d307183ec2160f3081846c226123095850c29613309d85ac2a6413201902c84615aaa122a78b2fd91ac5b614bfffb215906c876453219916c89644323191cc91649323d920c9464ab23592ec9364c3269937fff64b3275942c9c64fb26593cca0651328d952ca4655329994aca7658b2a1956cac656b2b9966caf6182ab923678e2ff11b85bc14efffb2c9968cb565bb2c196ccbb65c32e5974cbd65e3309982cbf66032f998acc36623319992cc76667ffd990cd1665332d99cccd668334999ecd366b33519aecd966c33559b4cdb66fb38d9b8cdd60daa2d1f676b2ed912c57612b670337bffece4670b3899ccce5673b3a99d6ce967633a19dcced677b3c19e2cf5fffb3cd9e4cf467b33dd9f0cf967d33f19f6cfd67f341da02cff6813411a00d03684b415a14d08683342da1ad0c6192aa923078a2fd11a85b414afffb0b9a1cd0f689b445a28d126883459a2ad1868e3465a36d1a68eb479a2ed20fffb0cda3ed23692b499a42d2269234b1a4ed2869534a5a56d2d69734bda60d33698b4d1a64d3a69b34d5a6ed3c6162aad23878d2fe91b45ba14d69cb4e1a77fff6a034f5a7cd3f6a13505a8cd436a23515a96d476a4b529a9ed48fffb535a9cd536a83545a98d566a93551aaed556ac3565ab4d5b6ae3579abad606b0b58dacad646afb599ac4d67618aabd23478f2ff91bc5be14f6b435a9ad9fff6b5b5c1ad2d6e6b8b5b5ae6d6f6b935ddaecd756ba35e5af0d7c6bf7ffdaf4d7b6bfb609afad816c2b611b0cd876c0360db12d8b6c63641b14d886c6b639b22d8f6c93655b2cd9961b2ad124e79730391dc5ce157fffb64db30d9a6cdb65db38d9d6cfb679b42da36d036adb44da56d23699b52da7fffb6b5b50daa6d636b9b5edb26dab6c5b60db66d9b6e1b6edb46dd36f1b76dbe6deb6e5b82dc06e13711c22dc561a2ad524a79530291d45ca155fffb855c2ce10709b849c34e1470bb861c32e1b70e3875c3ee1e710b881c44e24fffb88dc4ae297153899c4ee2c716b8a1c5ce30719b8adc5ee3271a38c5c6ae3771cb8e1c6ce3b71f38f1c74dc361baae523a79930491e45d215971ffffdc7ae42720b915c80e44721b921c8ce47724b929c9ce4b726393dca2e50726fffdca4e54729b959caee587303955cb2e5a72db975cbce6472e397dcc2e637313999ccae68733b9a5cd8dc861aaab525079830411e05d0158fffb9a9cd6e6d73739cdceae72737b9c1ce8e7673cb9e1ceee7173d39f1cfce7f73dfffdcfae80740ba0dd08e857433a09d14e88745ba1dd1ae897483a3dd18e8e748ba49d2ce9474d3a55d26dc661daadd25279a30511e85d415afffba5dd30e9d74cba71d36ea07513a79d3eea3750ba91d4cea57543aa9d4eeadfffbab9d52eac755babdd62eb0759bad1d64eb675abaddd74eb975c3aedd7aebc75f3b0dd80ebf7623b09d82dc961c2ad923c79630311d85cc156fffb0e5b8eec57633b21d92ec77653b2dd9aecc7673b3dda0ed17693b61daaed361d372fffeedb76a3b59db4ed776cbb79dbaedc7703b91dc6ee17733b7ddc4ee77753b95dd0ee97763bb5dd6dca61e2afd24c79f30791fc5de15f7773bcfffeeef61f3bddde0ef277abbe1decef177e3be5de8efb77d3c01dfeefdfffb111dfcf077823c05e06f02782bc29e0cf08784bc2de20f0e787bc31e2af0d7893c4de28f1778b3c65e30dd56242ae925a79d30691f45da15d6ea7ffde36f1a78ebc81e38f1e790bc7de52f22792bc9de46f267953cb1e56f28fffb759e5af2f7983cb9e62f337993cd5e6cf3879dbcd1e6ef3a79cbcf5e78f3e7a1bcfde80f427a0bd11e8edcc622aae125879c30611f05d815cfffbd15e8cf507a43d29ea2f547a4bd49eaef597a9be85f40fa27d1be95f48fa77d47ffdf4cfa97d53eadf58fad7d73ec9f60faf7d8becdf68fb67dabee5f70fb77ddbee9f78fc17e13ef5eacdd761eaaf125e7a830c12205f0168fffa4e1f7cfc37dfbf01f88fc57e3bf35f94fc97e33f39f96fcf7e63f21fa0fd1fffbf4dfa4fd54873f51faefd97ed3f59fb8fdb7ec3f79fbafe17f13f81fccfdf7f1bf95fc8fe77f43fa5eaadcd624aaf925479e30711f85dc15efffbd75fd4fec7f83fb9fdafef7f93fc5fe6ff47f5bfddfeaff97febfd9ff6ff8fffbd69ff8ffa7ff4002006fff800c012005005803402a00f008805c05601300d806404601d016808403deb6dce6232aed25679b30591ec5d615bfffc04a03101480bc04e03301e80d406e03901d80fc082049021812c08a04702a813c09a05102bfffc0a605d02f81640b606703281840d206303881ac0de06d03b81cc0ea07b03c81fc101e96dbf617aa7d21e77f2f7917c59e13f81f4107fff042821c112091047823411609304b8254152099050826c13e0a3052fffc13a0a705582c415e0b305a82b41720bb05b82f417e0c106183241960c5069831c19a0d106a835c1bdeb0dd9623aaf525c7a030812005e0160fffc19e0d906d83841ca0e906e83ac1c60e707b83c41da0ef07a83ec1fa101079fffc1f210507f841c212103086844c216111087845c23211b08a847423e123092848425212d09384ac261ebcdd86272b012627a130892045e2161625bd7212ffff84d426613709e84ec28213f09c850c28a1470a5852429a14f0a86257ffe1530ad7b2c2aa1590ab857c2c215d0b385942c616b0b785c42da1730bb85d42fe1790bd85f4301ec8dda6262b052607a230912085e4162fffab0989b0c1863430a1870c786243261950c586943321910cd865c33a19f0d0fffab2189f0d5868c35a1af0d9869c3521b113086e43761c513189944ce2690da89ac4da27113989d4379ed0ddc628ab3527a7ad30e92345fa16d7b5c4f226f13bfffc4fe27b13e8a145022831438a245162931468a3c52229b14a7b7452ffff14c8a7c53a2a71508aac5462a91528abc5662b51568ac456e2b915d8b0458a2c31648b1c36decede16292b0d2647a3309920c5e61637a6457bffef6d8b3457e2d11658b4c59e2d716a8b645c22db16f8b945c62e71748b73d9bfff1757a6c5da2ef1788bcc5ea2f717d8be46062fd17f8c0460a3071848c3c6223171868c2c399ed8dde62aab1526a7a530a92145ea1658c54633fff18f8c7462631b1908c9464e3231958ca465e32d1988cd46763391a0fffc67e3331a48d0c67a34519b8d3c68e3511a58d7469a3571aa8d646a635f1ad8d9c6c63611b28dac391ed4ddd6282b192667a630b12185ec1667b4fffe1c30e08dbc6d236d1b98ddc6e237f1bd8e046f237d1ba8e1471238d1cafffbdbe1d10e58e0c71e3971c38e4c72238b1cc8e6c73a3a11cf8e8c7523a51d58ebc74e3b11d68ecc3adee2ddb62a2b112687a430a12105e81646f047723bbfff8efc76e3b51e18ef47823c51e38f247963cd1ea8f4479e3d31eb8f67ffdbc51ed8f847c63e51ee8f9c7d63df1f68fbc7e23f31fa8fdc7d23fb2008ff47fe4031fc903438dee0ddf629ab292747aa30d12285f416afffc3d61f3203902c80a409208905c81e41520c904c84a41d20f908485241b215fffc3d21ed211909c85e43121990d487242d21b90ec89243d21f910c88a441223915489644d22791743ddee8de562b2b2d26c7ab30d922c5f616bfffa989e23228915c8b245322f916c8ce46523491bc8d646323a91b48ee479239fffbdce47b24191c490a47ea6391f492248b240923491e49724a926494649324e926c93e4a925292b43e1ef0de362dab392767ae30f12385fc16efffc9424a725792e497e4c325d92f49824c5266933c9924cb26393449aa4d3270fffc9c64e727293a49564eb27793c49ee581286960cb12587276964cb225852c79634b2a58b2cd93ec3edeeade662c2b252727a930c92245f2169876fffe5992cf965cb3a5a12d196b4b525ab2da96bcb625b32dd96dcb7a5b92dffffcb865c50ec972cb8e5c92e09744ba65d52ec975cbb65df2f09774bc65cd2d29794bda5eb2f393cc3e9ee4de462d2b712987bc316127061817cfffca165e92f7935cbe65f52f897e43fa5ff300980cbf66073069814bfa60f30487e7ffe60b308936ca2a61330a985cc3261d30d9894c466293199884c5662f31398b4c6a63731894243f5ef4de962cab312787ac30e12305f816c6e7fffe1bf0e79364c7263b31e98fcc866413269914c966493279944caa65332c88037a265bfff8824cae65d26e997ccc2665333998ccd266b33699c4cea67d33b99ccd0267933d94143a5ebedd26212ac923e79230111c85c4152fffc9626833428814d0e67f3479a24d2669134c9a34d2a69f3459a74d366a1351fffc4266a53539aac9666a93589ab4d5e6b335c9aecd7a6b53629adcd8e6c13649b0cd9a6d3367944c421ef2dec62eab7529a7bd316927461a17dfffca1e6d136a9b5cdb26db36f9b8cdca6cb36e9b84de26ef3799ba4dd66ed37a9bdfffe51737d9c14df26ff37e9c0ce127133809c1ce2271738a9c64e3671d38f9c94e467273959464429ef6dea62e2b3d27e7af30f923c5fe16f93d4e5e4f9fff93f4e5272d39d9c84e627353999d04e7a73f3a49d14e727433a3946ca3a74bfff9d54ea274d2309d3ceb67533ab9d8ceba7593b99d9cec27693b29dacede76d3bb93fc3a9ec0dd06202ac124079030011c05c0150fffce16770dfc9dd4f027833bc9decf1678d3be9e44f128a53c79e4d19a7953cefffb7ae7993cb9e6cf467b33d09ee4f4a70d3cf9ed4f827c7451a29cf6e8a1454a2b51568af3ee94c4471f18dfd637ab7d29e7bf317927c61e17ffffca225213d3a2cd1628b545ea2dd1728bf464a2ed1a28cf469a3651968d5478fffca4652546da3751ca7bb470a37d1ae8e3479a39d1ee8fd47aa46d1fe8ed462a3e51f69053ec949c40defeded62fab4127c7b03101240600170a40cfbfffec6c9565202907485a42521e90d48ca45523a91f490a495256935493fffca6a92d3f0a4bd25180b491a4f526293349ba5052869454a3a5252a294b4a9a5357829553f194a4475f1cdfe6372b7929c7be317127861c17e87843cbfff3c261fd2b67e74a7a55cfb69594b4a5752be96b4b6a6057dabeb4b788f317a21dfff9f952e27bf3f4a5952e69754c2a5fd2f29774beb0e530e9835e2a6357d297b3f594043b9ec2dd1620aac524279130091c45c2151fffa501eed299a6453269954cda67cfda9994cba68534a9a34d4b05d3c6bef4ce7c07ffe7ee922a69ca6e9ab4d7a6ed35a9b94daa70d37a9c14dfa7153a69c74e6af1d7e29e13f994e442defadf0630ab452827b13109244602171880c437fff3d5a7253967b14e7a744f869d54f3a7753ca9e94f6af35792bc34f5887fffe20b3f8a0053ae7bd4f7a7c53ea9f95e9afcd3e69ff61db0f57eac155e5bc258229fd41894f4441f02def6302b492847b23111248604172fffcf958c54fb9dfd3f6a0928fa84541ea17505a835426a19609afe5e6ac1960d636fffe5433fca814feea1550ea895436a1f5e8afed446f3160ebd6d886f0b5ecbccd8c2a2d4029504431ef8df1631ab4d2867b3311924c606173a00d01282f519a89d442a3151ba8e7ffec3f51db08588ac49788b405faaf597aefffd016a35407a8fcf8aa41521a9154b2a5b5fbb1058cac8d60fbd95e7af155e7bea5a06a63414956c489f1ae026392b892a47c23191288624182fffc96a55d52ea8f57fabff52fb0054c2c4b631b145ec2c6b79cb19de1af837c0fffd4caa67281a9a496ea71539a9ad88ec89684b13df1afab613bd7de6ef0f5ebbe1d8daa6f415958c485f1edff638ab852a27c131892846221817c97ffea81649aa0d50ac8b555b2454dacdb66cb375f5acdf7c4bf45f0afd77e9fffd51aa9af62aa2555ea87612b08d89ac8f683b1a5f5efb17c5bd8de76f135eabf6d9caad341b958447df20e006382b812a07c03181280620180aa44f5aa8ffff921d55aa93554b0a556ac73658b2ddfbafb37ecbfee04b0237fea924a7ea97419ab458dffff558ab5da62ce165cc005fc2fb57c8bda5e82f196acc09db02abb3d492242d1e48d9460229d11c87542e210d0548114fffb7ca1ff3faa9d556680d63bb25593ac97778b26dddaeeb774bb9ddcaee3770fffb7ba20d408a0d5942a8b57db2cd9c6d2b814bfe5fbefb77c7bd9de7ef176a9bbbdaf6ad5428957c481f28e0163a2b912a87c431a1290628184951500ec99682fffda1ad0b416b1c54eed117ffc08606302b828c13e09b04b8249597ffec7541fac84f92ce7687b4a5aa2d79816c015fc6fb97c9bdade86f1b779c14dbe2af942b94ec445f0adf3632ab5528a7b5312925460a175fffd5321def82ab6556eab963cb2d59d2cbf69cb4dda2ad336d4b4bda5ada36d07c8fffeac10f1a92dbeeac3570b45daaed35689b3ad976ca563eb15585ac055eec0cdb4eadd4299534449efcdf56332b5928c7b6313125860c176fffd499f0740aa93d5b6a9554ea91d5caae355eab7d5d6afd577abfd646b4b5a4fffbe1a83b580ac455d2ac5553a9f54aea2f503a77d36e98f4b3a4fd22e8ef463c025ab6b2541e959c48df26e03639ab8d2a67c3319928c626183fffd072d5d6aaabb5a76d612a3b58dabefbb854c01e05f0a382dc27e13b09b84cfffca96ced42aac9da32d656beb4f5b4b05781ac035fcafbd7cabdb5e8af1d77ac2adbeab4d42095a4495f2ae0463aab952aa7c531a929462a1859f47ffe7fb42eaafd97aacf678b27dafed836c2b75dbaadd36e8b73db9adcb6e49f37ffe84557a9ff5bf2b096d6b61dad2d4168eb3dd982ca763fb15d85ec075efc285bbab4f42d9524451f08df46322b512887b431212506081748925616af7fffb33d99ab03664b31d98acc367ab4fdbfad47724b91dc8ae43720fffc44eb2d5a8ab9dbe6ddb6d7b625adad45690b3e59a2ca9640b165862c095f0c295c9ab0540b95b4499f2ce0663b2b992ac7c631b129862c186702fffe84b40ca95558ed71677b47e0ab0ad82cc33e19b003864c31e18b0c3860fffb7da7d542cac35b72e09594c2c5bc306181cc045fd2fc17ccbdc5e92f2177cc34dcb2b5542495c44a1f30e0863c2ba12b07c831c12a0630188fffd656db16d9accdb7adab844b62e0bb083840c1fe0fb07b83cc1de0eb073838ad4daded8dfffac1db6ade7865c2bdbf705f81bc03dfcefbf7cbbdbde8ef1f77bc215c96b2f40d941c3cdec6dd3621aacd24679330191cc5c6153a9fd54a85ffffaa7d63ab135b0ad7d6bab5b5acad5d6fab7b5bcaddd6eab735b8a087ffeb6559cac655e2ac9550a9e54a2a29500a7653629894b0a4e52228e9460c365b22b894349544455f10df86342b612907b83141260610178fffc4627cf566acd5b6edc1880c35e1ab0fb868c3de1eb0f3878c3be1db0eb874fffc45a86358aadfdc9ee0386dc29e11706381dc02dfd6fc37cdbdcde96f2377dc3fdb7eb373e995ac4adf36e0b63dabad2b67cb31d92ac63618bfffd03add96ffb655bcb0b3894c3e624b123890c47e23b11b88cc45e22b113888fffda92d99409b7a5ca70fd86ec2d611b06581ec04dfdafc57cebdd5e9af2577ec4b5c0ab8343295e44b1f38e0c63e2bb12b87cc31e12b063818cfffbd3a4df708b83dc1ab0f718b59dc5ae2b714b89dc4ae23710b87dc3ae1b70cfffd66252b72a7a7dc0eddf6ddb63dad6d4368db3cd996ca363db14d856c035edc21dc5eb8543095bc49df2ee0763bab9d2ae7c731b929c62e187fffd09a82344ca10d0ce86b448a23d11a88b444a21d10a883440a1fd0fa87b43cfffd0da8474139ffcfae7af3c39d7ce6e70f3739afcd2e66f323987cbee5cf2d3c055c6ab3b44995cc4a5f32e0963caba52b27c931c92a4632189fffca5ab63744b65dd0ad93740b9fdcfae7b73cb9ddceae73738b9bdcdae6b73495dd703fff728b8e5c02deb6e1b66dae6d4b691b3ed9a6cab641b16d866c0b5f1c40dd0eb6f42794bc41deeede762bab1d26e7a730b921c5ee167acfd67bfff5b4ad9d6dab8b5d8aebd75abab5d4ae9d74aba35d0ae7d73ab9b5ccfffd70eb6b5a1ac6d5e6acb551a9ed4a6a2b501a76d36698b4b1a4ed2268eb461c49dcaebb544a95d44a9f34e0a63d2ba92b47ca31d12a863418afffdc76e5d730b97e20b1a38d0c67e33b19b8ccc65e32b1938c8c63e31b18b8c4fffdc16e836f1b8ce25710b871c2ee12706b821c06dfe6fcb7d1bdedea6f2b781c6adcb6bb344d95ec4b5f3ae0d63eabb52ba7cd31e92b463a18dad1ffff1835a0a07e2fb17b8bcc5de2eb1738b8c5be2db16b8b4c59e2cb1638b0aee7fff1a9412ad16263109870c2e6123069820c065fe2fc97d0bde5ea2f29780c605cc6b914389554469f14dfa6352b692947ba315126861417aa25ffff1fb8fcaede34b1f38f8c7be3db1eb8f4c79e3cb1e38f0c77e3bb1db8ecfffd0eb1ad8c2ae3626b10d872c2f612b06d822c075feafcd7d2bdf5eaaf2d782c7d5d16bbb44e95f44b9f3ce0e63f2bb92bc7ce31f12b863c18efffd72ae13758b8ddd5aeab754ba9dd4aea3750ba7dd3ae9b74cba5dd2ae93748aef7ffee8d732b8f5c2aded6e2b675aead4d692b3f59aacad642b17586ac0d5f2c4cdd66b93439954c465f12df9634ab652927b93149264612179fffddbaedb76cbb5ddaaed3768bb3dd9aecb764bb1dd8aec3760bafdd7aebb75cfffdd6ae8f733b8fdc2edef6e3b67daeed4f693b3fd9aecaf643b17d86ec0f5f3c7f5dbebbf44f95fc4bdf3ee0f63fabbd2be7cf31f92bc63e18fac7e2bb15b8acfffe2ab1538a8c53e29b14b8a4c51e28b1438a0c4fe27b13b89cc7dffff1a78bfac5e25f10786fc2de11f06781fc05dfdefc77cfbddde9ef2777fc55dd5eb8f437953c45df0edf7633ab5d28e7b7313925c60e177fffe3ab1d38e8c73e39b1cb8e4c71e38b1c38e0c6fe37b1bb8dcc6de36b1b38d8c7fffff1af8c3c57e26f10f873c2fe12f06f823c07dfeefcf7d3bdfdeaef2f783c75dd6eb9743b955c46df16dfb635ab6d2967bb315926c61617b
open Friedland.Binary.PivotSteps
def mask := geometric 6400 6664
def z0 : State := (groupRows 6400 56 (row 16 20 20 P) 119 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 6400 mask 17 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 6400 mask 17 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 6400 mask 17 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 6400 mask 17 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 6400 mask 17 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 6400 mask 17 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 6400 mask 17 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 6400 mask 17 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 6400 mask 17 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 6400 mask 17 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 6400 mask 17 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 6400 mask 17 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 6400 mask 17 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 6400 mask 17 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 6400 mask 17 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 6400 mask 17 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 6400 mask 17 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 6400 mask 17 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 6400 mask 17 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 6400 mask 17 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 6400 mask 17 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 6400 mask 17 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 6400 mask 17 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 6400 mask 17 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 6400 mask 17 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 6400 mask 17 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 6400 mask 17 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 6400 mask 17 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 6400 mask 18 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 6400 mask 18 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 6400 mask 18 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 6400 mask 18 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 6400 mask 18 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 6400 mask 18 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 6400 mask 18 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 6400 mask 18 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 6400 mask 18 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 6400 mask 18 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 6400 mask 18 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 6400 mask 18 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 6400 mask 18 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 6400 mask 18 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 6400 mask 18 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 6400 mask 18 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 6400 mask 18 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 6400 mask 18 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 6400 mask 18 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 6400 mask 18 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 6400 mask 18 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 6400 mask 18 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 6400 mask 18 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 6400 mask 18 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 6400 mask 18 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 6400 mask 18 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 6400 mask 18 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 6400 mask 18 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 6400 mask 18 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 6400 mask 18 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 6400 mask 18 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 6400 mask 18 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 6400 mask 18 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 6400 mask 18 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 6400 mask 18 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 6400 mask 18 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 6400 mask 18 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 6400 mask 18 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 6400 mask 19 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 6400 mask 19 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 6400 mask 19 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 6400 mask 19 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 6400 mask 19 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 6400 mask 19 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 6400 mask 19 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 6400 mask 19 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 6400 mask 19 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 6400 mask 19 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 6400 mask 19 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 6400 mask 19 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 6400 mask 19 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 6400 mask 19 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 6400 mask 19 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 6400 mask 19 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 6400 mask 19 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 6400 mask 19 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 6400 mask 19 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 6400 mask 19 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 6400 mask 19 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 6400 mask 19 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 6400 mask 19 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 6400 mask 19 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 6400 mask 19 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 6400 mask 19 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 6400 mask 19 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 6400 mask 19 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 6400 mask 19 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 6400 mask 19 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 6400 mask 19 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 6400 mask 19 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 6400 mask 20 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 6400 mask 20 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 6400 mask 20 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 6400 mask 20 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 6400 mask 20 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 6400 mask 20 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 6400 mask 20 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 6400 mask 20 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 6400 mask 20 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 6400 mask 20 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 6400 mask 20 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 6400 mask 20 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 6400 mask 20 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 6400 mask 20 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 6400 mask 20 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 6400 mask 20 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 6400 mask 20 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 6400 mask 20 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 6400 mask 20 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 6400 mask 20 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 6400 mask 20 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 6400 mask 20 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 6400 mask 20 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 6400 mask 20 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 6400 mask 20 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 6400 mask 20 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 6400 mask 20 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 6400 mask 20 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 6400 mask 21 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 6400 mask 21 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 6400 mask 21 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 6400 mask 21 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 6400 mask 21 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 6400 mask 21 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 6400 mask 21 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 6400 mask 21 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 6400 mask 21 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 6400 mask 21 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 6400 mask 21 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 6400 mask 21 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 6400 mask 21 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 6400 mask 21 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 6400 mask 21 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 6400 mask 21 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 6400 mask 21 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 6400 mask 21 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 6400 mask 21 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 6400 mask 21 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 6400 mask 21 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 6400 mask 21 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 6400 mask 21 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 6400 mask 21 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 6400 mask 22 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 6400 mask 22 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 6400 mask 22 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 6400 mask 22 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 6400 mask 22 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 6400 mask 22 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 6400 mask 22 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 6400 mask 22 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 6400 mask 22 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 6400 mask 22 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 6400 mask 22 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 6400 mask 22 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 6400 mask 22 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 6400 mask 22 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 6400 mask 22 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 6400 mask 22 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 6400 mask 22 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 6400 mask 22 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 6400 mask 22 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 6400 mask 22 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 6400 mask 23 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 6400 mask 23 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 6400 mask 23 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 6400 mask 23 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 6400 mask 23 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 6400 mask 23 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 6400 mask 23 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 6400 mask 23 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 6400 mask 23 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 6400 mask 23 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 6400 mask 23 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 6400 mask 23 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 6400 mask 23 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 6400 mask 23 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 6400 mask 23 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 6400 mask 23 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 6400 mask 23 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 6400 mask 23 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 6400 mask 24 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 6400 mask 24 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 6400 mask 24 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 6400 mask 24 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 6400 mask 24 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 6400 mask 24 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 6400 mask 24 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 6400 mask 24 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 6400 mask 24 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 6400 mask 24 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 6400 mask 24 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 6400 mask 24 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 6400 mask 24 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 6400 mask 24 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 6400 mask 24 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 6400 mask 24 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 6400 mask 25 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 6400 mask 25 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 6400 mask 25 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 6400 mask 25 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 6400 mask 25 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 6400 mask 25 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 6400 mask 25 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 6400 mask 25 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 6400 mask 25 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 6400 mask 25 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 6400 mask 25 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 6400 mask 25 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 6400 mask 25 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 6400 mask 25 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 6400 mask 26 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 6400 mask 26 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 6400 mask 26 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 6400 mask 26 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 6400 mask 26 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 6400 mask 26 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 6400 mask 26 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 6400 mask 26 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 6400 mask 26 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 6400 mask 26 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 6400 mask 26 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 6400 mask 26 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 6400 mask 26 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 6400 mask 26 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 6400 mask 27 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 6400 mask 27 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 6400 mask 27 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 6400 mask 27 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 6400 mask 27 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 6400 mask 27 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 6400 mask 27 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 6400 mask 27 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 6400 mask 27 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 6400 mask 27 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 6400 mask 28 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 6400 mask 28 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 6400 mask 28 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 6400 mask 28 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 6400 mask 28 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 6400 mask 28 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 6400 mask 28 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 6400 mask 28 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 6400 mask 28 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 6400 mask 28 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 6400 mask 29 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 6400 mask 29 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 6400 mask 29 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 6400 mask 29 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 6400 mask 29 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 6400 mask 29 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 6400 mask 29 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 6400 mask 29 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 6400 mask 29 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 6400 mask 29 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 6400 mask 30 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 6400 mask 30 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 6400 mask 30 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 6400 mask 30 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 6400 mask 30 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 6400 mask 30 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 6400 mask 30 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 6400 mask 30 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 6400 mask 31 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 6400 mask 31 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 6400 mask 31 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 6400 mask 31 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 6400 mask 31 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 6400 mask 31 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 6400 mask 31 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 6400 mask 31 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 6400 mask 32 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 6400 mask 32 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 6400 mask 32 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 6400 mask 32 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 6400 mask 32 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 6400 mask 32 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 6400 mask 33 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 6400 mask 33 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 6400 mask 33 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 6400 mask 33 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 6400 mask 33 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 6400 mask 33 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 6400 mask 34 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 6400 mask 34 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 6400 mask 34 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 6400 mask 34 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 6400 mask 34 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 6400 mask 34 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 6400 mask 35 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 6400 mask 35 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 6400 mask 35 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 6400 mask 35 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 6400 mask 35 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 6400 mask 35 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 6400 mask 36 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 6400 mask 36 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 6400 mask 36 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 6400 mask 36 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 6400 mask 37 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 6400 mask 37 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 6400 mask 37 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 6400 mask 37 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 6400 mask 37 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 6400 mask 37 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 6400 mask 38 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 6400 mask 38 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 6400 mask 38 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 6400 mask 38 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 6400 mask 39 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 6400 mask 39 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 6400 mask 40 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 6400 mask 40 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 6400 mask 40 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 6400 mask 40 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 6400 mask 41 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 6400 mask 41 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 6400 mask 41 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 6400 mask 41 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 6400 mask 42 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 6400 mask 42 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 6400 mask 43 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 6400 mask 43 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 6400 mask 43 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 6400 mask 43 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 6400 mask 44 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 6400 mask 44 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 6400 mask 45 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 6400 mask 45 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 6400 mask 46 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 6400 mask 46 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 6400 mask 46 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 6400 mask 46 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 6400 mask 47 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 6400 mask 47 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 6400 mask 48 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 6400 mask 48 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 6400 mask 49 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 6400 mask 49 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 6400 mask 50 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 6400 mask 50 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 6400 mask 52 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 6400 mask 52 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 6400 mask 53 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 6400 mask 53 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 6400 mask 54 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 6400 mask 54 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 6400 mask 56 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 6400 mask 56 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 6400 mask 57 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 6400 mask 57 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 6400 mask 59 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 6400 mask 59 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 6400 mask 61 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 6400 mask 61 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 6400 mask 63 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 6400 mask 63 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 6400 mask 65 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 6400 mask 65 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 6400 mask 67 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 6400 mask 67 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 6400 mask 70 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 6400 mask 70 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 6400 mask 73 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 6400 mask 73 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 6400 mask 77 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 6400 mask 77 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 6400 mask 81 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 6400 mask 81 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 6400 mask 86 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 6400 mask 86 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 6400 mask 92 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 6400 mask 92 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 6400 mask 100 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 6400 mask 100 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 6400 mask 109 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 6400 mask 109 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 6400 mask 122 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 6400 mask 122 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 6400 mask 140 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 6400 mask 140 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 6400 mask 169 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 6400 mask 169 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 6400 mask 226 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 6400 mask 226 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 6400 mask 282 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 6400 mask 282 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 6400 mask 1 z197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 16 20 20 119 P 6636 ops=true :=
  PivotSteps.verify_of_pass 16 20 20 119 P 6636 ops (by decide) (by decide)
    (PivotSteps.append 6400 mask 17 6619 z0 z1 step0 (PivotSteps.append 6400 mask 17 6602 z1 z2 step1 (PivotSteps.append 6400 mask 17 6585 z2 z3 step2 (PivotSteps.append 6400 mask 17 6568 z3 z4 step3 (PivotSteps.append 6400 mask 17 6551 z4 z5 step4 (PivotSteps.append 6400 mask 17 6534 z5 z6 step5 (PivotSteps.append 6400 mask 17 6517 z6 z7 step6 (PivotSteps.append 6400 mask 17 6500 z7 z8 step7 (PivotSteps.append 6400 mask 17 6483 z8 z9 step8 (PivotSteps.append 6400 mask 17 6466 z9 z10 step9 (PivotSteps.append 6400 mask 17 6449 z10 z11 step10 (PivotSteps.append 6400 mask 17 6432 z11 z12 step11 (PivotSteps.append 6400 mask 17 6415 z12 z13 step12 (PivotSteps.append 6400 mask 17 6398 z13 z14 step13 (PivotSteps.append 6400 mask 18 6380 z14 z15 step14 (PivotSteps.append 6400 mask 18 6362 z15 z16 step15 (PivotSteps.append 6400 mask 18 6344 z16 z17 step16 (PivotSteps.append 6400 mask 18 6326 z17 z18 step17 (PivotSteps.append 6400 mask 18 6308 z18 z19 step18 (PivotSteps.append 6400 mask 18 6290 z19 z20 step19 (PivotSteps.append 6400 mask 18 6272 z20 z21 step20 (PivotSteps.append 6400 mask 18 6254 z21 z22 step21 (PivotSteps.append 6400 mask 18 6236 z22 z23 step22 (PivotSteps.append 6400 mask 18 6218 z23 z24 step23 (PivotSteps.append 6400 mask 18 6200 z24 z25 step24 (PivotSteps.append 6400 mask 18 6182 z25 z26 step25 (PivotSteps.append 6400 mask 18 6164 z26 z27 step26 (PivotSteps.append 6400 mask 18 6146 z27 z28 step27 (PivotSteps.append 6400 mask 18 6128 z28 z29 step28 (PivotSteps.append 6400 mask 18 6110 z29 z30 step29 (PivotSteps.append 6400 mask 18 6092 z30 z31 step30 (PivotSteps.append 6400 mask 18 6074 z31 z32 step31 (PivotSteps.append 6400 mask 18 6056 z32 z33 step32 (PivotSteps.append 6400 mask 19 6037 z33 z34 step33 (PivotSteps.append 6400 mask 19 6018 z34 z35 step34 (PivotSteps.append 6400 mask 19 5999 z35 z36 step35 (PivotSteps.append 6400 mask 19 5980 z36 z37 step36 (PivotSteps.append 6400 mask 19 5961 z37 z38 step37 (PivotSteps.append 6400 mask 19 5942 z38 z39 step38 (PivotSteps.append 6400 mask 19 5923 z39 z40 step39 (PivotSteps.append 6400 mask 19 5904 z40 z41 step40 (PivotSteps.append 6400 mask 19 5885 z41 z42 step41 (PivotSteps.append 6400 mask 19 5866 z42 z43 step42 (PivotSteps.append 6400 mask 19 5847 z43 z44 step43 (PivotSteps.append 6400 mask 19 5828 z44 z45 step44 (PivotSteps.append 6400 mask 19 5809 z45 z46 step45 (PivotSteps.append 6400 mask 19 5790 z46 z47 step46 (PivotSteps.append 6400 mask 19 5771 z47 z48 step47 (PivotSteps.append 6400 mask 19 5752 z48 z49 step48 (PivotSteps.append 6400 mask 20 5732 z49 z50 step49 (PivotSteps.append 6400 mask 20 5712 z50 z51 step50 (PivotSteps.append 6400 mask 20 5692 z51 z52 step51 (PivotSteps.append 6400 mask 20 5672 z52 z53 step52 (PivotSteps.append 6400 mask 20 5652 z53 z54 step53 (PivotSteps.append 6400 mask 20 5632 z54 z55 step54 (PivotSteps.append 6400 mask 20 5612 z55 z56 step55 (PivotSteps.append 6400 mask 20 5592 z56 z57 step56 (PivotSteps.append 6400 mask 20 5572 z57 z58 step57 (PivotSteps.append 6400 mask 20 5552 z58 z59 step58 (PivotSteps.append 6400 mask 20 5532 z59 z60 step59 (PivotSteps.append 6400 mask 20 5512 z60 z61 step60 (PivotSteps.append 6400 mask 20 5492 z61 z62 step61 (PivotSteps.append 6400 mask 20 5472 z62 z63 step62 (PivotSteps.append 6400 mask 21 5451 z63 z64 step63 (PivotSteps.append 6400 mask 21 5430 z64 z65 step64 (PivotSteps.append 6400 mask 21 5409 z65 z66 step65 (PivotSteps.append 6400 mask 21 5388 z66 z67 step66 (PivotSteps.append 6400 mask 21 5367 z67 z68 step67 (PivotSteps.append 6400 mask 21 5346 z68 z69 step68 (PivotSteps.append 6400 mask 21 5325 z69 z70 step69 (PivotSteps.append 6400 mask 21 5304 z70 z71 step70 (PivotSteps.append 6400 mask 21 5283 z71 z72 step71 (PivotSteps.append 6400 mask 21 5262 z72 z73 step72 (PivotSteps.append 6400 mask 21 5241 z73 z74 step73 (PivotSteps.append 6400 mask 21 5220 z74 z75 step74 (PivotSteps.append 6400 mask 22 5198 z75 z76 step75 (PivotSteps.append 6400 mask 22 5176 z76 z77 step76 (PivotSteps.append 6400 mask 22 5154 z77 z78 step77 (PivotSteps.append 6400 mask 22 5132 z78 z79 step78 (PivotSteps.append 6400 mask 22 5110 z79 z80 step79 (PivotSteps.append 6400 mask 22 5088 z80 z81 step80 (PivotSteps.append 6400 mask 22 5066 z81 z82 step81 (PivotSteps.append 6400 mask 22 5044 z82 z83 step82 (PivotSteps.append 6400 mask 22 5022 z83 z84 step83 (PivotSteps.append 6400 mask 22 5000 z84 z85 step84 (PivotSteps.append 6400 mask 23 4977 z85 z86 step85 (PivotSteps.append 6400 mask 23 4954 z86 z87 step86 (PivotSteps.append 6400 mask 23 4931 z87 z88 step87 (PivotSteps.append 6400 mask 23 4908 z88 z89 step88 (PivotSteps.append 6400 mask 23 4885 z89 z90 step89 (PivotSteps.append 6400 mask 23 4862 z90 z91 step90 (PivotSteps.append 6400 mask 23 4839 z91 z92 step91 (PivotSteps.append 6400 mask 23 4816 z92 z93 step92 (PivotSteps.append 6400 mask 23 4793 z93 z94 step93 (PivotSteps.append 6400 mask 24 4769 z94 z95 step94 (PivotSteps.append 6400 mask 24 4745 z95 z96 step95 (PivotSteps.append 6400 mask 24 4721 z96 z97 step96 (PivotSteps.append 6400 mask 24 4697 z97 z98 step97 (PivotSteps.append 6400 mask 24 4673 z98 z99 step98 (PivotSteps.append 6400 mask 24 4649 z99 z100 step99 (PivotSteps.append 6400 mask 24 4625 z100 z101 step100 (PivotSteps.append 6400 mask 24 4601 z101 z102 step101 (PivotSteps.append 6400 mask 25 4576 z102 z103 step102 (PivotSteps.append 6400 mask 25 4551 z103 z104 step103 (PivotSteps.append 6400 mask 25 4526 z104 z105 step104 (PivotSteps.append 6400 mask 25 4501 z105 z106 step105 (PivotSteps.append 6400 mask 25 4476 z106 z107 step106 (PivotSteps.append 6400 mask 25 4451 z107 z108 step107 (PivotSteps.append 6400 mask 25 4426 z108 z109 step108 (PivotSteps.append 6400 mask 26 4400 z109 z110 step109 (PivotSteps.append 6400 mask 26 4374 z110 z111 step110 (PivotSteps.append 6400 mask 26 4348 z111 z112 step111 (PivotSteps.append 6400 mask 26 4322 z112 z113 step112 (PivotSteps.append 6400 mask 26 4296 z113 z114 step113 (PivotSteps.append 6400 mask 26 4270 z114 z115 step114 (PivotSteps.append 6400 mask 26 4244 z115 z116 step115 (PivotSteps.append 6400 mask 27 4217 z116 z117 step116 (PivotSteps.append 6400 mask 27 4190 z117 z118 step117 (PivotSteps.append 6400 mask 27 4163 z118 z119 step118 (PivotSteps.append 6400 mask 27 4136 z119 z120 step119 (PivotSteps.append 6400 mask 27 4109 z120 z121 step120 (PivotSteps.append 6400 mask 28 4081 z121 z122 step121 (PivotSteps.append 6400 mask 28 4053 z122 z123 step122 (PivotSteps.append 6400 mask 28 4025 z123 z124 step123 (PivotSteps.append 6400 mask 28 3997 z124 z125 step124 (PivotSteps.append 6400 mask 28 3969 z125 z126 step125 (PivotSteps.append 6400 mask 29 3940 z126 z127 step126 (PivotSteps.append 6400 mask 29 3911 z127 z128 step127 (PivotSteps.append 6400 mask 29 3882 z128 z129 step128 (PivotSteps.append 6400 mask 29 3853 z129 z130 step129 (PivotSteps.append 6400 mask 29 3824 z130 z131 step130 (PivotSteps.append 6400 mask 30 3794 z131 z132 step131 (PivotSteps.append 6400 mask 30 3764 z132 z133 step132 (PivotSteps.append 6400 mask 30 3734 z133 z134 step133 (PivotSteps.append 6400 mask 30 3704 z134 z135 step134 (PivotSteps.append 6400 mask 31 3673 z135 z136 step135 (PivotSteps.append 6400 mask 31 3642 z136 z137 step136 (PivotSteps.append 6400 mask 31 3611 z137 z138 step137 (PivotSteps.append 6400 mask 31 3580 z138 z139 step138 (PivotSteps.append 6400 mask 32 3548 z139 z140 step139 (PivotSteps.append 6400 mask 32 3516 z140 z141 step140 (PivotSteps.append 6400 mask 32 3484 z141 z142 step141 (PivotSteps.append 6400 mask 33 3451 z142 z143 step142 (PivotSteps.append 6400 mask 33 3418 z143 z144 step143 (PivotSteps.append 6400 mask 33 3385 z144 z145 step144 (PivotSteps.append 6400 mask 34 3351 z145 z146 step145 (PivotSteps.append 6400 mask 34 3317 z146 z147 step146 (PivotSteps.append 6400 mask 34 3283 z147 z148 step147 (PivotSteps.append 6400 mask 35 3248 z148 z149 step148 (PivotSteps.append 6400 mask 35 3213 z149 z150 step149 (PivotSteps.append 6400 mask 35 3178 z150 z151 step150 (PivotSteps.append 6400 mask 36 3142 z151 z152 step151 (PivotSteps.append 6400 mask 36 3106 z152 z153 step152 (PivotSteps.append 6400 mask 37 3069 z153 z154 step153 (PivotSteps.append 6400 mask 37 3032 z154 z155 step154 (PivotSteps.append 6400 mask 37 2995 z155 z156 step155 (PivotSteps.append 6400 mask 38 2957 z156 z157 step156 (PivotSteps.append 6400 mask 38 2919 z157 z158 step157 (PivotSteps.append 6400 mask 39 2880 z158 z159 step158 (PivotSteps.append 6400 mask 40 2840 z159 z160 step159 (PivotSteps.append 6400 mask 40 2800 z160 z161 step160 (PivotSteps.append 6400 mask 41 2759 z161 z162 step161 (PivotSteps.append 6400 mask 41 2718 z162 z163 step162 (PivotSteps.append 6400 mask 42 2676 z163 z164 step163 (PivotSteps.append 6400 mask 43 2633 z164 z165 step164 (PivotSteps.append 6400 mask 43 2590 z165 z166 step165 (PivotSteps.append 6400 mask 44 2546 z166 z167 step166 (PivotSteps.append 6400 mask 45 2501 z167 z168 step167 (PivotSteps.append 6400 mask 46 2455 z168 z169 step168 (PivotSteps.append 6400 mask 46 2409 z169 z170 step169 (PivotSteps.append 6400 mask 47 2362 z170 z171 step170 (PivotSteps.append 6400 mask 48 2314 z171 z172 step171 (PivotSteps.append 6400 mask 49 2265 z172 z173 step172 (PivotSteps.append 6400 mask 50 2215 z173 z174 step173 (PivotSteps.append 6400 mask 52 2163 z174 z175 step174 (PivotSteps.append 6400 mask 53 2110 z175 z176 step175 (PivotSteps.append 6400 mask 54 2056 z176 z177 step176 (PivotSteps.append 6400 mask 56 2000 z177 z178 step177 (PivotSteps.append 6400 mask 57 1943 z178 z179 step178 (PivotSteps.append 6400 mask 59 1884 z179 z180 step179 (PivotSteps.append 6400 mask 61 1823 z180 z181 step180 (PivotSteps.append 6400 mask 63 1760 z181 z182 step181 (PivotSteps.append 6400 mask 65 1695 z182 z183 step182 (PivotSteps.append 6400 mask 67 1628 z183 z184 step183 (PivotSteps.append 6400 mask 70 1558 z184 z185 step184 (PivotSteps.append 6400 mask 73 1485 z185 z186 step185 (PivotSteps.append 6400 mask 77 1408 z186 z187 step186 (PivotSteps.append 6400 mask 81 1327 z187 z188 step187 (PivotSteps.append 6400 mask 86 1241 z188 z189 step188 (PivotSteps.append 6400 mask 92 1149 z189 z190 step189 (PivotSteps.append 6400 mask 100 1049 z190 z191 step190 (PivotSteps.append 6400 mask 109 940 z191 z192 step191 (PivotSteps.append 6400 mask 122 818 z192 z193 step192 (PivotSteps.append 6400 mask 140 678 z193 z194 step193 (PivotSteps.append 6400 mask 169 509 z194 z195 step194 (PivotSteps.append 6400 mask 226 283 z195 z196 step195 (PivotSteps.append 6400 mask 282 1 z196 z197 step196 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex6400

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7938 : BoundedSquare 18 21 :=
  LiftTwo.bounded 18 21 Ex7938.P 8213 Ex7938.ops (by decide) (by decide) Ex7938.check

theorem witness6400 : BoundedSquare 16 20 :=
  LiftTwo.bounded 16 20 Ex6400.P 6636 Ex6400.ops (by decide) (by decide) Ex6400.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness7938
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness6400
