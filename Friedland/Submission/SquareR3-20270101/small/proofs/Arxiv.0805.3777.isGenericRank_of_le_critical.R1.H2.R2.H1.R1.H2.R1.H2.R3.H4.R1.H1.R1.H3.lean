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
namespace Friedland.Binary.Ex7406
def P : Array Point := #[(13836,3231672,6358183),(14586,3528011,339608),(4243,8098907,4288884),(7962,3396834,7702708),(12842,6961311,2544372),(15857,3997986,3003536),(9559,7479792,7617804),(3579,4233621,1168313),(4618,1172273,6340146),(1554,5187256,6705875),(4105,8281731,7631505),(8726,8244203,5915414),(13275,5049121,7567917),(2408,2601707,828487),(11958,618597,7540003),(13935,5737674,2769896),(7736,4696058,844743),(5797,3642098,2652451),(10009,5372261,7658892),(3351,8108482,4634905),(7816,3713582,7258746),(8542,2185168,522440),(13190,7704642,4602824),(15008,117791,782422),(11792,7047196,3345575),(11637,6919302,6585458),(10948,5245110,9587),(10026,4140432,6946299),(14215,2794541,2046073),(11965,2728012,5902582),(14262,528351,1602787),(15025,4760626,1859788),(3910,6738947,8116316),(2335,6737558,4554930),(7340,765175,674829),(16273,2684813,7340765),(8323,8371593,7825178),(8017,914844,2528719),(9032,2441846,5927067),(2045,4592268,2791314),(13345,7736392,4532228),(3330,8085264,6706081),(9883,4590499,4929290),(4713,3732839,768666),(9770,6693565,3228785),(5195,4828911,2030943),(4757,1542403,1588730),(13459,1566401,276593),(10040,8231739,5508459),(4261,3997432,579530),(1472,5693550,6355243),(2134,7354883,1254520),(15129,324149,7067069),(1315,7534423,5866345),(15124,6957184,4534881),(11199,3282430,7028523),(11556,4400446,2312187),(8550,6808436,1975532),(13918,1805240,7508132),(11133,4947611,6922811),(15561,3518378,4862835),(4510,3779598,4132693),(10818,5378749,8357217),(11473,7691861,8241476),(12998,2997817,690995),(5314,5140398,967624),(7970,4924740,5286060),(5494,7089025,1597014),(3982,135972,6136177),(4441,982594,5916764),(3613,3121068,6665446),(2794,2789516,3574648),(13368,521709,843958),(12831,1227744,7174967),(11431,1835206,379451),(13388,4813938,5320109),(14910,7856097,4481178),(9866,5709196,620731),(438,1043910,5326766),(3089,5086336,6963268),(9437,1004079,3281703),(1500,3104959,6994795),(16065,973466,305279),(9921,181501,1632348),(15746,8142754,1551658),(11766,1039308,4020104),(3451,6099821,6717150),(1001,7859867,5698778),(374,4565378,3570350),(10168,851446,7012060),(4259,587239,1852451),(1180,5426807,2525488),(5740,3658009,1512617),(1001,4224810,3918581),(646,5003679,846589),(11458,8289918,3282263),(3267,2182156,3007780),(14818,6137092,3944460),(13736,7569077,7704786),(9336,1421237,5852708),(11021,1706367,8108000),(12573,486967,6615662),(11079,1327151,7091936),(2654,2871526,4441552),(4108,983253,5006250),(15097,3710400,5583507),(2865,110762,3956281),(11163,3438536,7550570),(9325,7338394,4266448),(15033,2612599,5443649),(5852,3260168,7026812),(10775,2104976,1286920),(9185,5795042,104324),(7504,6220777,663320),(5504,6199317,383330),(8919,2356219,1131100),(3935,6393518,7995429),(7895,2954683,5118189),(4717,5648918,3013199),(9672,7943222,7482165),(10384,7161979,5209971),(2169,6003051,2602965),(6358,6278755,3476391),(13581,5459582,677155),(25,4987673,1613210),(11446,2805165,1342847),(3923,1871481,5346894),(7343,3176331,5958848)]
def ops : ℕ := 0x17ffc000001001801400800afff802000e006004802c01a00e008003001e011009804802801500b005c03001f00c806c03402200f0070040023012009804e02500e80a004202bfff80a405a02a01600b806003201780c406603501b00d006e03a01c80f407803f01c00ec0820400217ffc07c046022010c08a047024812c09004d025013c09805002701440a405402981540ac05702c01640ba05a02d81780b806202f818c0c006103281a3ffe06903201980ce06b03501b00dc07103801b40e406f03981dc0e807603d81d40fa078fff81e40f407f03f02000f80820418204108086042821c110089045022c11808d047024811e091048024c12809504b825813209804e027413409f04f026fffe0a005082881460a405302a815c0a5054829c15a0a805582bc1620ac05802d0165fff05982d81720b705a82e01740bc05e82ec17c0c005f83081880c5061830418e0c606403381980c9065032c19e0d006683441a60d206a83581a80d906c03681bffff06d83741ae0dc06f03801c20e2072038c1ca0e607383ac1d00ec07483b41ddfff07503c01e60ef07883d81e80f207b83e81f20fc07a83e01fa0fb07f040020610408083fc204105083041c210109085043021610e0878440224111089fffc22c11708c843423411508c047422811b08f847023c1210910480246125092049824ffff09404a425412b09604b425c13009884c826612f09a84d026e13909b04f427013a09d84f827813f0a085002881450a1850828c1470a585202941490a67ffc29a14e0a785402a61510a905502aa1570ac85602b615d0ad05582b815e0b0057c2cdfff0b085882c61680b205942d216d0b385a82d816b0b785c02dc1710b985d02e41750bb05dc2fa17a0bc05f82f21840bf85f02f61800c0860830c187fff862431018b0c886283181920c6863c32a18e0c8064c3282120cb065c3301a01098850423fff10b085c43221810d087443621510e088443c22010f888844e22411188ac44a22c11488a044c23011788a845a22e11988c446423511c08d846e199fff88d047223a12008ec47a23c12088fc484243122091848e24512508f8492248126092c49bfff127093c4a425012889644a825312b09544ae25a12e09604bc25f12e896c4c226213009904ca26313489984ce26813509ac4de26d13709c04d819f138fffc4e427413a89cc4ee27913d09f04f627e14189f44ec28213c09fc5002861420a20503fff1428a245142871458a3051c28f1490a3452229d1480a5052a29314b0a6053229714d0a8853829b14f0a805422a51538aa053e2a31530aa854819afff8ab45522ab1580ab85622ac1598abc5642b415b0adc5782b515c8ae857c2b815d8af45802c1fff8afc5862c41628b0858c2ca1638b205922cb1670b305a22d31690b5459e2cd1680b505b22d716d0b585b62d816e0b745bc2e516f8b845c019cfff8b885ce2e31720ba45d62ea1740bb05da2e61780bb85e22fa17b0bcc5de2f217a0bdc5ebfff17c0bec5f22fc17f8bf45fc3001808c0860a3031830c1c6083091840c2861830b1878c346223131870c4862031518b8c5062c31818e0c686361a218c8c77ffe32018f8c8464a31e1930c8c6483271948c8865032b1950cb866032c1988cb465e332fff8ccc66833519b0ce466e33819d0cf067633d19f8d0068234319f0d086883461a28d1c6963481a78d4469234c1a50d346a034e1a90d546ae1a11ac0d4c6b8356fff8d646b435d1af0d506b635f1b00d8c6c83611b28dac6c43671b50d986d1fff1b70da46d836d1b88dc86de3731ba8dd86e03741bb8de06f237b1bd0df06fa3821bf8e0c7023841c00df870a3861c38e2071238b1c50e3471c19e1c80e44719fff1c78e5c72a3921cc0e6472639a1ce0e6c73a39e1cf8e8c7423a01d20e8874bfff1d38e987523aa1d40eac75e3b11d90eb47663b0211108c84842521310a084e42921510b885842f21690ac86643521890c886043621c10d07681a321d10f087643721c90f7ffe43e22010fc882442222111489644322311248904472281128899fff226913c8a244e22991488ac45722a11548b845922e91608b645f22d11848bc460233918c8c446423291a48d646623611a08dc46a23691bc76a1a423a11cfffe47023891e08f247223a91d88f647723e91f08f447e241120c8fe484243920090248bfff921490c4882461224914493247124091a48f24a125892249224b925493449824c927493649c24f92789444a6251928094e4a125412907741a9fff92949524aa25592b89644ad25612bc9604b425b12c496e4b925a92ec9704bc25992e897a4befff93009824bf261130c9884c526393189904cb266132499a4cf26713289a04d226893509a64d726a93589b04da26d93649ba4e026f13707701a7fff937c9c24e327113a49c84e6272939c9d44eb27413b49dc4ef27813c49d84f327b93d09e44f6fff93e49ea4f827d93e8a0250227e14109fc4fd28014149fe5072819418a1050a288942ca1250e2881434a2450c287944ca2851528b146876e1a6fff945ca3251b28e1484a3a51828f9478a445202919490a4a528294949ca5852629514aca5ffff29694c0a6852e29894c8a6a53329b14e4a7653729e94e8a7853e2a194e0a8a5492a31504a7e5442a0151ca9854b2a71508a9054d2a5154c7761aafff953caa45542a81544aac5582aa955cab655a2ac9570aba55e2af9580ac25652b1959cacc564fff95a0ad25622b695acad456e2b795b0ae05712ba15c8ae65762bb95e0afa5792bd15fcafc5752c01604af657c2c1160cb085852c4161876c1a52c3fffcb1258c2c5162cb1e58e2c81648b1a5942ca9658b265972cc1674b3259a2ce166cb3c5912d0967cb405a42d37ffcb445a82d196a8b525ac2d596b8b5a5af2d896c8b665b02da16d8b705b72dd9704b725b52dd1700b7c5c22e2969c72c185fff9710b865c72de1718c6663431b98d4c7063931b18ecc7864031e98f8c8464331d18fcc88646fff991cc826453259920c9464d3279924ca064e3261944ca665632a195cca465932a9968cb066032e1974cb66633311978cbe66133297207721a8fff9724ccc66733419a4cc866b33519b0cde66d33a19c0ce267233719cccea67633c19e4cf45ca33d99dfffe67c33e99f8cfe6823421a14d026803419a18d1068b3461a24d0e68f3469a40d1468e3489a48d286953499a58d2e69834d172c77a1acfff9a6cd3a69c3509a64d4469e3519a80d4869f3529a98d506a73551ac0d566a93579ac4d5a6b2fff9ab0d666ae35a1adcd6a6b635c1aecd7c6bc35e9ae8d726bf3629b00d866c13641b08d8e6c93621b34d946c63659b30d9c6d036797347781abfff9b44dac6d236c9b54da66de36b9b6cda86d836e1b68dba6df3701b84dc46e53731bacdc66e4373fffcdd06ec3751bbcde46ed3749bccddc6f037a9bc4dee6f637a1be0df46fd37e1be4df66fe3801bfce047033809c14e08708383173077c1adfff9c24e187073851c2ce2270f38a1c38e207173899c34e2471538c1c68e3271638d9c70e3c71d38f9c80e43fff3921c98e4a72a3939c88e527283919cace5872e3989cb4e6472f39a9ccce6073639a1cdce7073939d1cece7c73c3a0973877e1aefff9cf4e8673f3a21d00e847453a31d1ce927483a51d3ce9874d3a81d2ce9c7523a89d54ea87533ab7ffceae7593ad1d60ec075c3ae9d6cebc7623af9d84ecc7633b21da8ed07673b29da4ed676f3b81db0edc76d3ba1dc8ee67713bb173c7801affff9dd4eee7783bd9de4ef477d3be1df8efe7833c01e10f0a7863c09e1cf1a7883c11e30f127913c57ffcf1e78b3c71e48f287983c99e54f207973cb1e68f3e79b3ce9e64f3879e3d01e88f427a53d39e90f5a7aa3d19ea4f567a83d617407861b2fff9e98f5c7af3d99ec4f647b03db9ed0f727b53de1ee8f807b83de9f04f767bf3e11f18f93fff3df1f14fa27c43e19f30f8e7ca3e41f2cfa67cd3ea9f48fa87cf3eb1f64fb47dd3ec1f70fae7db3efa114fbc846424211d08884a3f0975c78c1b5425fffd09284c428213509c84f428a14d0a485442b21550b085942ba1690b885d42fa1810b7fff43121790c8861431a1990ca86a434a1a10d686c433a1bd0dc870438a1c90ea86d439a1d90e887743c21e90f287c43da1f91008833f017547881b343efffd10488144221fd10a888443221d11c889446222911688d448a23d12489344a2259120897fffa25513089d44f22711348a0452226d13289f451a2851448a545322a11568ae453a2a91528ad457a2b11608b345922c51688b53f117647901b745b7ffd16e8b845ca2e91788be45da2fd1808bd461230d1888c6460a31d18a8c8466a325197fff466232919c8cf46823451a48d4469a3691ae8d546b23611be8e046f23711b28dd471236d1c68e6470a3911d08eb472a3a91ce8ec3f197447821b0474a3b91dbfff47823cd1e48ef47a23c51ea8f647ba3e51f48f847da4051f88ff48023f5205fff47f2415206906484241d208909485a439218911485243521e91348aa44122891248ba45923091b48ca46924091c48ea47923e9213f617507941b9ffffffd244923493249124e925494a4a125492e495a4bd258930496a4c926a931499a4d926fffffffa4d127293849d24ed27894049ea4f927e9414a1250d2929454a2251928e94b4a4252929894d4a725492a294f4a825512a69563f4174878e1b64aba557ffe9584aca56d2b895a4af257d2ba9604b0a58d2c49654b325912ce9694b525b12d696ffffa5b92ea96d4b8a5c12e69794b925a12e89764bba5e12f697a4bf25f52f89804c0a5fd3109824c1a61130a9874c4a61931898e3f2976c7961ba4c6fffd32098a4c5a63d3249914caa64d3289974cb26693369984ce266533a9a04cf267d34ffff4d0a6893469a44d2a6993509a94d526ad35e9ac4d6a6b93689b04d8a6d536c9b84dba6e93729bd4de26ed37c9c14e1a6fd3809c23f497687921b84e2a727ffe5d84e527113969ce4e327313a29cd4e8273d3a49d34ea27693ac9d84eaa75d3b29db2ee2773ffe9de4f027753c49e64f4a78d3ce9ec4f2a7b93d09ea4f227b53d6a554f8a9593e09f34f9295d3eca5852ca9694b69f43f5177879a1bcfffa9714baa6052fa9794c4a61531a9a54c8a6553329a14cea6b53529b14daa6e53a29c14dea71539a9e3ffea7253aa9f14eea7653da9f54fea7953d2a05504a8053f2a1150ea83542aa19510a89545aa39514a8d547aa315269ef3f5978079e1be54afffd520a915492a5d528a9954d2a6152ca9e54eaa6d544a9f5522a7154caa0550aa8d54bfff553aaa9550aa9555aab5558aae557aac5560ab35592ad5568ab655baae9570ac155caaf157cabd55fab01584abb562ab115869f93f7977c79c1bdfffab1958eaca564ab21596acc5672b355a2acf5682b4d5a4ad456bab595aaad856cab715b5fff56dab795baadf5702b855c6ae55722b895d0ae7575aba55ccaea576abb95deaf457b2bc15e2aec5792bcd5f2af757dabd55f89fb3f717747981bbfffabe15faafa57fac01602b0257f2c1160ab035832c1d610b09586ac2d614b0c5872c3d625fff5882c45626b1558a2c7d62cb1758c2c65634b1b58f2c7163ab215922c95644b20594ac9d64cb235942cad654b2c5972cc165a9fd3f997887a21c0598fffd65eb32599acd166cb3759cacd5670b3d59e2ce9676b405a12cf967eb435a0ad11690b455a5ad1fffeb465a4ad3169ab4e5a82d2969eb555abad456a6b525aa2d596b0b595ad2d6d6b8b5f5af2d756c8b605b3ad856c49fa3f697907a61c25b2ad8fffeb665b42da56d6b6d5b72da96d8b6f5b82dcd6e2b745bb2dc96eeb755bcadf16f7fff5bc2de96fab7e5c22e016feb815c2ae19704b835c42e25716b8e5c52e1d726b915c62e3571eb905c92e5172ab965cc2e5d7329fe3f897847a01bf5cdae7bffeb9c5d02e7d734b9d5d42e85744ba35d4ae9174cba55d3aead754bae5d62eb5760baf5d8aecd768bb2fffaed576ebb85de2ee976cbbe5dcaeed782bbd5e12efd780bc45e1af1578cbc75e42f25794bcc5e6af397969df3e716f475819b5e8af3d7a4bd0fffaf4d7a8bd75eaaf597b2bdc5efaf6d7b4bde5eeaf897c6be15f02f917cabe65f42f9fffebe95f5afa97debec5f8afd17dabee5fc2fd97e6bf75f82fd57f8bfa5fcafed7fcbfd6002ffd8ccc01601300d80aa003f817947a81c3fffb19d8d09fc60231b18d2c6a635b1b98dac6f63931c18eec71639b1d18eac7663c31e58f8a02fffb1ed8f4c7d64131fd8fcc80640b20d90cc84642b21d912c8a6473235916c8c644323d924c91649b251920c9564b326d8149ff3fa178c7a41c164bfffd93ec9d64c3265934c9e6503285938ca3652b289948ca76543299952caa655b2b195acae657b2c3ffecb165932cd968cb565b32e196ecba65db2f5978cbe65cb2fd982cc3661331198ccc0662b31d996ccc664b32181aa053fa97987aa1c4fffb33999ecca66833359a2cd266a335d9a6cd566b33619b2cdb66e33799b4cdf67033759c3fff672b38d9ccce467133a19ceceb674b3a99d8ced67733d59decf067b33c59e6cf467933e59eecff67c33e99facfc67db3f980ea073fc97a07ae1c6fffb401a02d02683340da08d0a682b421a16d07684b435a20d0c6873445a24d13687b455a2cd1468bb467ffed1868eb471a34d1e690347da36d21691b499a4ad276913491a54d2969434ada5cd2c696b4c1a66d32697b4c5810a043f9179c7ac1c5501b4d1a6ffff69d34d5a7ed3669cb4e1a7ad3b6a034f1a82d426a1b511a8cd456a4b51da7dfff6a52819a90d4c6a7352da9ad4f6a8354daa2d526aa3555aaed566ad3565ab0d5c6adb575abcd626b0b581ac6d666afb591816a083fb97b87ba1ccfffb595aced686b4b5a9ad8d706b6b5c5ae4d6f6b5b5cdadcd756bb35d1aeed786bd35f5af9fff6bcb5edafcd806c135fdb02d836c23615b0ed866c43629b18d8b6c6b625b22d8e6c7b641b24d956c9b659b2ed946cc3671820a093fc17bc7bc1cdfffb681b34d9b6ceb679b32d9f6d13685b46da46d336a5b4eda56d436a9b58dad6d5b6c1b5dfff6d7b6c5b66db46d936d9b6adb76dcb6e1b74dbb6deb6f9b78dbf6e0b701b88dc66e13715b86dca6e5b71db9adce6e4b751818a013ff97c07be1ce6e43741b9edccfffb749ba6dd16eab75dbacdd86ecb771bb6ddf6ed3785bc0dde6eeb78dbc4de46f47ffdbd8de56f3b7a9bccdeb6f6b7b9be0df16fa37bdbe4df56fb37cdbf2df76fc37f1bf6dfa6feb7fdbfce01700380981ea0a40117c47c01cffffb039c08e067043815c0ee09705b829c1ae0c7073841c1ee137093845c28e1670c3865c2ac1170dfffdc38e1e70fb881cf0e7770eb9f1cf2e7e73d39fdcfae8073dba05d04e83742ba1dd12e847443a29d0ce8b7463885826a1040017c87c21d04fbba3dd1dfff7483a35d28e91749ba49d2ae9774b3a61d34e9974dba79d3ee9c7503a8dd3aa14750ba89d4bfff7533a91d4eeaa755baa1d5eeac754bab5d5ceb27583acdd62eb475bbad5d76eb675cbaf1d70eba75f385d80c9f53f2174c7841b175ffffdd82ebd7613b11d80ec3763bb35d90ec6762bb25d96ecc7653b39d9eed17683b49daaedbfffbb4ddaeed676a3b65db8eda76ebb61dbeede7703b85dc8ee27733baddcaee77763bb9de0ee97743bc5dc6eef779b889832a1240297d07c61d2fffbbc9ddaeea77a3be9deaef877bbbe5e04efc77f3bd9dfaeff77dbc01e02f037823c19e18f0afffbc15e0ef08786bc39e1ef09785bc49e22f1378abc41e2ef1878cbc59e28f1a78ebc79e36f2078e3c89e42f1f791b88d82aa1340097d47c81d3fffbc95e48f26795bca1e54f27797bcb5e58f297973cc1e66f34798bcd5e6cf377993ce1e76f3979d3cf7ffef3f7a0bcf9e78f407a13d11e86f4a7a2bd1de92f487a5bd35e98f4f7a8bd19ea8f4e7a83d49eb0f557ab3899824a0b3fb17a47b01c7fffbd6deb8f537acbd75eaef5a7af3d7dec0f627b0bd8decaf697b23d99ed4f677b5bda1edaf6f7b63db9ee6f71fffbdc1ee4f747babdd9ef0f777bcbde9ef8f7b7bebdf9efef807c0be09f08f857c33e0df0ef8f7c4b80d7e49e13e816fc75c19d7c53e33ffef887c5be39f24f8d7c8be41f26f977cc3e51f2cf957ccbe75f38f9f7cd3e6df43fff7d1be81f3cfa27d33e95f48fa77d53ea1f52fab7d63eb5f5cfb07d8bee1f5efb37d93ed5f68fb67dcbee9f7cfbd7dbb8a1828a1140197dc7cc1d5fffb05df76fbc7dfb891f82fc07e1bf11f84fc57e4bf31f8cfc87e3bf35f94fcb7e8bf39f9ffff60b3f49c4efd57e9bf65fa0fd67ed3f6dfa8fdc7ebbf61fbcfdd7efbf99fcafe07f13f8dfcefe17f53fa5fd0fec7f5b8a5830a1540217cc7c41d17f73fb5fdffff7f83fc5fe4ff57fa3fcdfeeffb7fc3fd9ffcff9800c009ff8ffd8004019ffffff801c01200f008806401601300a807404201b00f808c04a02701580b406202f01b80ec06603501e810408605b01f80e38b1836a1840397d87ca1d4811408e059fff813409604902e81940c211102f845c22a063089846c23211d08f848424e123037fffc24a13109484b425612f09984d426e13d0a0853c27213b0a1852427e1450a5851c2a21550a685842ae1690a9819b8a9834a1640497e07ce1d6fffc2b215b0ae857c2c61670b585942e216d0b785cc3061750bb85e42fe17b0be860430a189fff861c31618d0c8863c32e1930ca86643361a30d0867c35219d0d286ac35a1af0d886d434e1b70dc86fc3661bb0e081a3895844a1740417e87d21d8fffc37a1c50e387243961c30e9873c02e1d70e687443aa1d90ed877c3ca1e10ee87a43c61e7fff87ac3da1f10f780a43ea1f70f987e43f61fd0ff880440a209101882c40e20d109884442a217107886c43221d10f81ab8c9842a1b40517e47d01d7888fffe221112889c45222b11688cc46222f11a88f447223711f8914476241123890c49224b12bfffc49a24f12c894c4b625f12a89444c225d13189a44ca26f13689ac4e226713a89cc4f627714089e450e28b13f81b38cd848a2040317f87da1dcfffc51227d1418a3450a28f1488a5452629714c8a6c53a29f1508a8c54a2a71568aac5522b5157fffc5662b715c8b0c5622bf15d8b045962bd1668b2458e2c51678b4c5a22d716c8b545c22df16e8b8c5b62eb17681c38ad84aa1940617ec7d41d9fffc5d22e51738bc40e62ef17c8bec5e62f517b8bf45fe3031828c1c61a3091808c2c61e319fff822c6263151888c5c63a31f1918c946363211948c9c65632d1988cbc6763351998ce466e33d1a08cfc6863491a281db8d5846a1a40597f07d61dafffb09dc691a38d2c69a34f1a98d446be3551ac8d5c6ba3631b08d6c6ce3651b68da46d6370c2671bfffe3731b78ddc6ea37d1bd8de46fe3811c48e0c70e3851c58e3c71a3911c98e5472e3991cd8e8474a3a71d181eb8d9852a1f40697f47d81db8e7475bfff1cf614475e3b11d98ea476a3b71d58efc77a3bb1e48ee478a3c31e38f2c7b63c1fff616479a3d11ea8f3c7a63d71ec8f847be3e51f38f747c63e91f68fac7e23f31fc8fd47ee3ff1fd90047fa40320381d38e5856a2740798147e81e371d7ffe3ef202902c81240d207905482241320f906484242321690a484a42b218909c86642ffff71c486a43721d90e487a43f220910c88a447226912c8a245f224913c8a646122a94cc8ae53522c94dca7653922d82338ed854a1d40918047e01dffffca7a54129f950ca8a5472a595248ce54d2a79544aa65552ab956cab255d2af958caca561234fffcad65692c2959cae65752b795b4ae25792be95fcaee5812bd960cb0e5932c59644b1258f2cb9664b1a595231821b8f985aa2840b98187ea1e4fffa03a46522e9684b3a5a52cf966cb4e5ab2d196bcb525ad2d896ccb6e5b52dc96fcb865bbfff91b4b825c47e6972c8365d12de974cb8e5cd2e79724bae5db2ea9764bd65e12ee977cbce5e32f297c4bd25f3235824b8f1864a1e40817fc7dc1ddfffc11e5ed2fc97d4bee5fd2f797ecbfe603300983cc0a60d304981cc2a61130c982cc26617fff8224c3e61b30e9894c4262331498b4c5662f31b98c4c4e63331d98d4c7264132198f4c8a64732a98fcc9664923d81e390185ca1c40a180c7e41e1fffcc9e46f2399934cb2651329995ccb665d331997ccd266133299accce66d33799ccce267f24099d4cee67dfff99ec83a6873409a24cf26853469a3cd166933419a44d3a69534f9a6cd566993509a94d2e6a3238813b8698129f83f3975878a1b491d4d5bfff23e9abcd626a735a9adcd666b935e9aa4d766c335f9b04d8e6cd3659b44d9e6c5fff92249166c93699b5cdaa6d936d9b74dbe6e13759b94dc66f73769ba4dde6e73789bccdea6f937d9bfcdfa70324282538f585ea2340e182c7f41e9fffce0a7013839c2ce227093879c34e2671538d9c5ce3271d3929c84e3e7233979ca4e6a727fff9cace5a7373989cfce667393a19cf4e767413a79d14e9274b3a39d34ea27553ac9d4cec67673ab9d74ebe75b23f82638fd860a2140b181c7ec1e5618c122761fff9d94ed27713b69dacee67773b79deceea77d3bc9e14f027833bf9e1cf1278ac39fffcf1a78f04b9e44f2a7933cc9e5cf3679d3d09e9cf3e7a33d29eacf527ad3da9ebcf627b73d99ee4f767bf246826b90987aa2c40c18287f21e8fffa8958692489ef48ee7c33e29f04f967c73e49f44f9a7d33ea9f64f9e7e13eb9f6cfbe7ddfff514b0da4a92569facfda7e53f39f8cfde7e93f89fdcfea7f33fc9fed0067fd4029ffd002809403a03501e813241827b91d874a2a40c98207ee1e6827502e81540efffd03281b40fa08504a823413a0ad05282f419a0b506a83141da0fd07a843051a127ffe841422a11d09684f428a1550b685342ea16509a85742fa1950e286f439a1d50fa87743ca55d0f68812438283905866a2240898007de1de81450fffff052a20d10a89d443a2252b288b4aaa56d2c295d4b5a57d2c69674b6a5952e296f450829fffe973029a2452d297b4bca60d2ee9854baa61d2fa98d4c7a6553129934c5a65d33e9914cea6653368a525582a390d86aa2440998087e21e0a6a5147fff4d2a6853569a34d3a6d536e9b14d9a6e537e9bb4e0a6f538e9c54e4a7353a69c3fffa2353969cf4eaa7653a29df4eba7853c69f54f6a7953d29eb4f7a7c53f29e74fba8353fa9f34fda8054068b525782ab911876a2b40d18247f01e782c7ffe4b125ba7fd426a05431a81d42aa0f508a86542ea1f50da875442a25511a89d456a2ffff82bc972497514a29d45aa33518a90546aa3b51ea90d48ea49525a93548aa3f528a93d4a6a5952aa95d4b68ab25d82d3925870a2e40e98307f61ea725513e8b1fffa9854bea5d531a9ad4d2a6d537a9c54e6a7953ba9d54f6a7d541a9fd516a85454fffb916a8f447aa0550ea8d544aa5d522a9954faa75536aa5554aa85546aa7555aab5562ab3557aae557e8b325a82db91987ca3140d983c7fc1edfffc9664bd55bab3556aabb456ab1558eabd565ab4d59ead156aab65592ad756dab8d5baadffff92fc9828af573ab855d2aed579ab955eaaeb57bac055feaf9581abf560ab07586ac3d612b1157dac2d6428d126382eb9318a0a2d41718748181fbfffa6c9fc9408ac5562eb1358cac6d64eb25591aca5656b2f59cacc5666b35596acdd67ab3bfff82b51b6b3f5a0ad0d6893675a7ad2568eb515a9ad556aeb5f5acada56c2b5d5b1ad6d6dab655b7adad6ce8cb26e830394587ea2f40f18347f81ebfffd19e8d545ca35d6e6b715baae056fab775bfae15716b835c4ae1d71ab915c7ae4d72ab99fffa3351ca8bd5cea18572eb9b5d8ae8573ebaf5d9aead76abb75d6aeed772bbd5e0aefd78ebcb5e4af0d78a8d926182e3981884a3e41698708161fa926fffebcd5e8af3d7a6bd95edaf7d7c2be35eeaf957cebe95f5afbd7e6bf55f6afe57f6bf1fffaff57fe499600b01d7eec0b601af55746b795a5ac755deac1549a99546ea094eda6b52fec09608b03d81a8f9271839393989ea3f417987881a1fcfffd1a6c1360aa24d832c2360eb05c9aec2760fb08586ec1b612b0bd852c2d61cb0d587ac3b266fffd87ec4144ba375886c49622b11d89ac51625b13d8c6c556beb5e5af6c656bbb5fdb12d816c3b69d8d28df26582f3935882a3040f98387fa1ec716fffe479247a255b0ad8b6c1b645b1ad8f6c9b66db56da56cab6a5b2edad6d8b6bdb66dc1283725db6bfff26cb6ddb7e8996ddb6e5b7add36e4b715b86ddb6eab775baedd96efb7c6332de16f1b7958ce8c724981f38c183ea0e3fd17b07b61cafffd0cec736f4933d8d6ded636b7adbcedef6f9b805c06df7703b815c12e0b706b83e3371cffff936d8dec7f70ca1a5c26c79708b855c36e1770fb885c62e1d71ab895c5f2258fac71e33ee338d0b90593a8e926f832398d8a4a41418187c81c1fdfffd1c2c93650b3cdc6ee3971db8f5c7ee45723b90dc92e4f725b975cc6e4d72fb94dcd2e61648fffd1dac95735b9958a6e6d737b99dce2e75739b9ddd02e7973db9f5d26e8f745c725d1ae918e5ba659368fd27082fb93d878a3241018407fe1eea2ddd3a8bbfffa2fdd2ae9774fba85d36ea7754bae63af1d18e6ba8e3ef1fb8ffc7e640f251471a3add8bfff755baedd4a80b75ebb063faec3765bafdd9b22b8ecc80e447227902c756347229956bb2592e8c124a81fb8b983aa0c3fd97a87b21c8fffd74ac56e61bb1d932ecf768bb55da6edd76bbb65dd2efb775bbc5ddeee7779bbd5ddaf71fff7285946ef777ebbe593eeff780bc0d74ef737a2bc5de12edb756b9fdca2e236fab71db33231929be8594a8fb282838b9898a6a40418988081e1fefffd1de90362cbabde16f19782bc6de2af1f78ebc85e4af27791bca5e56f2f796bcdde72f43fffa3fd1e2f31799bd1d94ef4b7a4bd35e9ef557a9bcd5e22ee375aba1dcb2e2b6feb73db431db957bd5d95290128483a39998a2a424199888822200bd4595bffea44a4adeb6f5d7afbd85eb2f777bcbdf5f0af7b7babdfe352fa98d3c6763571affffa41de0ecb17c0be0a722f637c9be1df46fcf7d2be264b3209959bf4e34b22d900c74df3f5bb917c00595e92728783ab9958a8a4341918848201ff928494bfff61860e5f16cb779fbe9d96afab7d7becdf5b23592bc8ce4b6fb992fd7b64ab5e928562049cffff677bedd8eecc17dabf65f62fbb8d6bf0e56b20bb0bc77642323fb0dc8e6b7f5eb931bff597e8c324e82038bd83ca0d3fe17ac7b41c9fffa0860cb485be3636afbf7c7be45956fd57cac9864baf9b7e8c9b650361f8f1d70eb7b619077fffd98cffb7eba4a5f82fdd7edbf35fbf1b17f1c77e41b267b67c9fe507237b0ed7beb8367595bbf859ea911272830b951888a3341118448001ef93249d7fff62ebd9decac717b6bfed8f7005932c9a6517287942ca3e513677b3cdb4eda3673286fffc9a2cc5661c7958eafe57ffc0a60071b7909c9be51b2b195dca56cfb241b10d7c6b8b6d995cc01d99a905276833394d886a3441198488021f0fffd90588b806b0ae5371b3473c025f7b2bd7e4cb8e5bb2db948cafed5767bb53da96d476a0c55fffd25accb817b3ee0bb08b970c04e5d7399987cf1ee5733db6ad08ed0336bb12d7deb936a99fac2e599290f274831395588ca35412184c8041f1b3b5a02cf7805bf9e58701580cc047fff2c1807ca765bf2e5985cc26dbb731bafdb5ee5f759fffb33e056cd381bb1f60b70578f0c83e52726b963ca5ee5b2e9b70daced0b23bb14d7eeb9b75b986c06d9fa92f28b83b39a58b0a4741b1894828203fffd0d693181dc0b6597317844cb160c331999bccfee1f339b57cceebe7705b81dc06dff6fdfffc0c60ca8c5819a1b65cf035976cc466833159e6dd76e67371b6ddab6cff343b11d7d6b8f7099cfc1659f293728a839b9918aea4641a989082620283d7fff085989c0f668f367843cdb611f3699b2cdcee6b375b85dd96e0f78fbb0dd8ef13787fffc12617608382fc23653331f9cdcd167ef3c99bbdda6e6f70db6fdac6d074afb13d7e6b97791a12c3a5a4693528883c399d8aca4541a188c824201c05d8bf069fffa0de08306b833c8f65df31b98ecc96e7373bbb3de2eed77bdbddde4ef6f7b57f5a43608ad1b81fce5ffff06d848cf166f73f3bcaddbee7b713b72daded134abb16d7feba37bfa10c1bd8b683920b7fd37a57b09c73db1694728183fffb95a4c5659c076126cd197acbc6643323b2dcdbecaf655b29d946c9f64db25d926c8f645fff72949a6cd567fcc9e0730639cacf0e7e37b9bc6ddb6e7f711b71dad6d0f4a9b15d7f6b9f659a0fc2cda4293328983e39a18b4a4941c189c82c205a44d9b334d9bcfffe5932f3678cbe603f3fbbcddf06f977c5bf8dfbefdb7ebbf4df9efcb7e349cfffe726d09870b2066ff34b9e0cfbe83b7c3bccddc6e83715b73dae6d1765db17d806ba77f3a53c2d5a3a909277835395d890a3741318548081f3fffe08e49f067c26e0e30779aacbde6a334f9ebcf566933d19e7d15e797453a28d13e89b44b079fffe0ea4a37f6d2ce16f0e3a15cff67a73a19becd4e6572fd967ca864e724590bc7a63777cda2cc25da4e91b278831b965892a38413985880a1f4fffdfde0d1682bfc612b043825bfa613f09d852c2661530bd860c2fe1d711788ac39622310ffff835da0f0e7868c28e0f3055812bfe5f96f9d7b7bd05e26ee575bba25cb6e2d6ffb745b4779d9ffc44da3e93b28c83db9a98b2a4841b989882a204fffda074019fcc29e7b340548ad01e807743c2adf26f8f84fbfde12f093847c22e10f08383ffffa46673ad25876ce0e8134279edd156fef7cfbd0ddcee8b717b74daeed1b65fb18d80ebab857a58c465a1693d28e83eb9ad8b6a4a41c98a082e206b227ffecb9696c1ce6b30839c3ce8e85342da17d236917489a43d216907481a3fd1f68f7479642fffda1f0af65dd2d619345da18d0367bf3a59c4cd6e65b2ff968ca8e4eb24790cc7ae37b84da49c46da5691727a834b96188ea3641298508061f2946e1970b1fffce9e76b0c39d8cebe75b3ab9d4cf769733e5a88d43ea1b50ba84d41ea0b503fff93ce1e711d850d2b692345fa19d0467c73b99c5cd7665f301969ca964ef24990dc7b637f851a8ac3159b694128f83f39b58b8a4b41d18a48302077367ffed1566ebfde0f74159c0cedefeb859bfce2070ff797c3de1e70ef875c39e1c70df86dfff72d591ad29866d1a698b0efc2ed25f0037d3bd2dddee9371bb76dafed23663b1ad81ebb3885a90c485a2694529184039bd8bca4d41e18ac834209fffe1e3461a31c3e68db45bc17d0d6ffb829c13e097047821c0fe077037819c0be05702781188fd04e86ffff863d19693b87dc2dd2defff7d1bd1ddd6e8f719b75daf6d1f661b19d816baf82ba89c3d59be8c925382138c5840a0f3ff17b47b81cbc09e0a6d2ffffc1361bb0d3896c4ae253127892c48e29f14d8a5c52628f1458a1c50627f13d672fffe2630ff86cc2ae0fb04f810bfcdf8af977b4bcede1aedf758ba0dcaae276fcb72db3b88ba1dc56da7291f27b836b971896a3a414986080e1f6fffc9fac87840c3ee8cf471c5ce22710f8b3c41e2bf15b8abc54e29f14b8a3c50e27f13b89bfff93e5a670d58a8d45e97f88dc29e0c70077d5bcfdde6e9771db77db06d27665b1bd826bb78b7a37c3f591693f294841b9c98c2a5041f98b883a20cfffd9c348fa5dd0fe93785fc73e2c71c78e1c6fe3771b78d9c6be3571a78d1c67e3371978c9fffcf9e886cd7a4fd46f16b88fc30e0cf00b7d7bd3ddeee9b71fb78db0ed2b667b1cd82ebbb8eba60c555a6a94d29584239cd8c4a5142018bc83c20dfffc0aa89ba66d32e9930cfa79d02e9df4eda75d3a69cf4e5a71d3869bf4dda6dd3669af4d5fffc3dd1e751d02bd30e92b46ba1cd03e7c33b39c2cd5e6532fb966ca7e4e324390ac79e37382da78c55da6294329083fb9b98baa4c41d98a8832208fffda2ece76b7b435a6ed3b6b3b595ac6d616afb575ab6d596abb555aa6d516a7b535a96d49fffb4f5a22ceb65eb23d8c2c33602af5d752b7b5a6ac7d5e2ac354aa99d472a0b4eea6bd3037a9a7bc405ad2947292840b9c18bea4e41e98b083620afffd1eb12faabd106aa743daa7d536a97549aa3d516a87541a9fd4f6a77539a9bd4d6a675314a5c54ffff519a7dd2f6943473a22d05e7d33bb9c6cd7e66330396aca9e4f324b90ec7be3838bbaaac4eda328f726a82cb92186ea2640a98107e61e2c416207fff89ac4ce27315d8c4c61e30b1838c0c5fe2fb17b8bcc5de2eb1738b8c5be2db16bfffc56626f10986dc2b60ff051811bfd5f8ef997b5bcf5e1eee1759ba15caee296fdb735b3f8e5a8fc635ad694929384139c58c0a4f41f18b483820bfffe9fb525a94d49f17b973cb8e5bf2db96bcb4e59f2cb963cb0e57f2bb95bcace55f2ab953fffd31eaa3499a7ae3a7187895c33e0e70177ddbd7de06ea7725b7bdb26d3766db1fd846bc797ba91c62dae294f296842b9d18c6a5242098c083e20ec437fff94d883b38f28f945ca1e50727f93dc9de4e726f935c99e4c725f92dc95e4a724f9258c8ffff2f2ce9885e3bf183893c32e0df0137dbbd6ddfeea3723b7adb1ed3366bb1ed83ebc394ba95c58da82923280837b97989aa3c41598688121f8b5b7fff9d7ceac63f2eb9cfce6e72f3939c7ce2e70f3839bfcdee6ef3739b7cdae6cf3639affffb5172fb94f8afe3cf18b897c34e0ef01b7dfbd8de0eeab727b7cdb2ed3b66fb20d84ebcb9d1aacc64dae695129784339d58c8a5342118c484020ffffe2cf4cfac2d3e6b0357fabed5eeaf3577abad5ceae356fab6d5aead3567ab2d58eac355f8cafffeab752da7fd346947475a23d0667d73bd9c7cd8666730596bcaa64f724d90fc7c63878f1ac3c595a8692127f8373975898a3b41518648101f7fffeb6f5b5ad9d6c6b5f5adad5d6a6b4f5a5ad1d686b3f59dacdd666b2f595ac9d646b1f58dfffd626abb52fa80d34e94b477a24d06e7db3bf9c8cd8e66b30796ccaae4fb24f910c7ce38b9d9adcc65daea953298843b9d98caa5442198c8842210c37f24391fc8effff233917c8ae44f22390fc86e42f213907c82e40f2038ffc7ee3ef1f38f7ce9ffff2ef94986be3b717f891c31e0d700f7d9bd5ddf6e9f721b79db16d2f669b1dd836bbf91bac1c585a7e91d27d836396d894a39414185c80c1f5ffff3579a9cd3e6973479a1ccfe677337999ccbe657327991cc7e637317989cc3e617307981cedffff2ff951c91e3d718f899c35e0f701f7e1bd9de16eaf729b7ddb36d3f671b21d856bcf9adac5c5a5a8e925281838397d89ca3d416186c8141f9
open Friedland.Binary.PivotSteps
def mask := geometric 7406 7680
def z0 : State := (groupRows 7406 60 (row 14 23 23 P) 128 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7406 mask 12 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7406 mask 12 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7406 mask 12 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7406 mask 12 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7406 mask 12 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7406 mask 12 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7406 mask 12 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7406 mask 12 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7406 mask 12 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7406 mask 12 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7406 mask 12 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7406 mask 12 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7406 mask 12 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7406 mask 12 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7406 mask 12 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7406 mask 12 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7406 mask 12 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7406 mask 12 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7406 mask 12 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7406 mask 12 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7406 mask 12 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7406 mask 12 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7406 mask 12 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7406 mask 12 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7406 mask 12 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7406 mask 12 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7406 mask 12 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7406 mask 12 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7406 mask 12 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7406 mask 12 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7406 mask 12 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7406 mask 12 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7406 mask 12 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7406 mask 12 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7406 mask 12 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7406 mask 12 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7406 mask 12 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7406 mask 12 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7406 mask 12 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7406 mask 12 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7406 mask 12 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7406 mask 12 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7406 mask 12 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7406 mask 12 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7406 mask 13 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7406 mask 13 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7406 mask 13 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7406 mask 13 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7406 mask 13 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7406 mask 13 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7406 mask 13 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7406 mask 13 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7406 mask 13 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7406 mask 13 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7406 mask 13 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7406 mask 13 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7406 mask 13 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7406 mask 13 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7406 mask 13 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7406 mask 13 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7406 mask 13 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7406 mask 13 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7406 mask 13 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7406 mask 13 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7406 mask 13 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7406 mask 13 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7406 mask 13 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7406 mask 13 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7406 mask 13 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7406 mask 13 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7406 mask 13 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7406 mask 13 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7406 mask 13 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7406 mask 13 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7406 mask 13 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7406 mask 13 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7406 mask 13 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7406 mask 13 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7406 mask 13 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7406 mask 13 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7406 mask 13 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7406 mask 13 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7406 mask 13 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7406 mask 13 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7406 mask 13 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7406 mask 13 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7406 mask 13 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7406 mask 13 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7406 mask 13 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7406 mask 13 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7406 mask 13 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7406 mask 13 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7406 mask 13 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7406 mask 13 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7406 mask 13 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7406 mask 13 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7406 mask 13 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7406 mask 13 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7406 mask 13 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7406 mask 13 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7406 mask 13 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7406 mask 13 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7406 mask 13 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7406 mask 13 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7406 mask 13 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7406 mask 13 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7406 mask 13 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7406 mask 13 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7406 mask 13 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7406 mask 13 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7406 mask 13 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7406 mask 13 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7406 mask 13 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7406 mask 13 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7406 mask 13 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7406 mask 13 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7406 mask 13 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7406 mask 13 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7406 mask 13 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7406 mask 13 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7406 mask 13 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7406 mask 13 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7406 mask 13 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7406 mask 13 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7406 mask 13 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7406 mask 13 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7406 mask 14 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7406 mask 14 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7406 mask 14 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7406 mask 14 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7406 mask 14 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7406 mask 14 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7406 mask 14 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7406 mask 14 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7406 mask 14 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7406 mask 14 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7406 mask 14 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7406 mask 14 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7406 mask 14 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7406 mask 14 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7406 mask 14 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7406 mask 14 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7406 mask 14 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7406 mask 14 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7406 mask 14 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7406 mask 14 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7406 mask 14 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7406 mask 14 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7406 mask 14 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7406 mask 14 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7406 mask 14 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7406 mask 14 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7406 mask 14 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7406 mask 14 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7406 mask 14 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7406 mask 14 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7406 mask 14 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7406 mask 14 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7406 mask 14 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7406 mask 14 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7406 mask 14 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7406 mask 14 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7406 mask 14 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7406 mask 14 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7406 mask 14 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7406 mask 14 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7406 mask 14 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7406 mask 14 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7406 mask 14 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7406 mask 14 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7406 mask 14 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7406 mask 14 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7406 mask 14 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7406 mask 14 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7406 mask 14 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7406 mask 14 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7406 mask 14 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7406 mask 14 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7406 mask 14 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7406 mask 14 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7406 mask 14 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7406 mask 14 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7406 mask 14 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7406 mask 14 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7406 mask 14 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7406 mask 14 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7406 mask 14 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7406 mask 14 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7406 mask 14 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7406 mask 14 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7406 mask 14 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7406 mask 14 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7406 mask 15 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7406 mask 15 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7406 mask 15 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7406 mask 15 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7406 mask 15 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7406 mask 15 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7406 mask 15 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7406 mask 15 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7406 mask 15 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7406 mask 15 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7406 mask 15 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7406 mask 15 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7406 mask 15 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7406 mask 15 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7406 mask 15 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7406 mask 15 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7406 mask 15 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7406 mask 15 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7406 mask 15 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7406 mask 15 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7406 mask 15 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7406 mask 15 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7406 mask 15 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7406 mask 15 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7406 mask 15 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7406 mask 15 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7406 mask 15 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7406 mask 15 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7406 mask 15 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7406 mask 15 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7406 mask 15 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7406 mask 15 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7406 mask 15 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7406 mask 15 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7406 mask 15 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7406 mask 15 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7406 mask 15 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7406 mask 15 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7406 mask 15 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7406 mask 15 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7406 mask 15 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7406 mask 15 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7406 mask 15 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7406 mask 15 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7406 mask 15 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7406 mask 15 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7406 mask 15 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7406 mask 15 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7406 mask 15 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7406 mask 15 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7406 mask 15 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7406 mask 15 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7406 mask 16 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7406 mask 16 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7406 mask 16 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7406 mask 16 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7406 mask 16 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7406 mask 16 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7406 mask 16 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7406 mask 16 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7406 mask 16 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7406 mask 16 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7406 mask 16 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7406 mask 16 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7406 mask 16 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7406 mask 16 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7406 mask 16 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7406 mask 16 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7406 mask 16 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7406 mask 16 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7406 mask 16 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7406 mask 16 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7406 mask 16 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7406 mask 16 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7406 mask 16 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7406 mask 16 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7406 mask 16 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7406 mask 16 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7406 mask 16 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7406 mask 16 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7406 mask 16 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7406 mask 16 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7406 mask 16 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7406 mask 16 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7406 mask 16 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7406 mask 16 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7406 mask 16 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7406 mask 16 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7406 mask 16 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7406 mask 16 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7406 mask 16 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7406 mask 16 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7406 mask 16 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7406 mask 16 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7406 mask 16 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7406 mask 16 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7406 mask 17 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7406 mask 17 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7406 mask 17 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7406 mask 17 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7406 mask 17 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7406 mask 17 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7406 mask 17 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7406 mask 17 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7406 mask 17 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7406 mask 17 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7406 mask 17 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7406 mask 17 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7406 mask 17 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7406 mask 17 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7406 mask 17 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7406 mask 17 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7406 mask 17 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7406 mask 17 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7406 mask 17 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7406 mask 17 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7406 mask 17 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7406 mask 17 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7406 mask 17 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7406 mask 17 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7406 mask 17 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7406 mask 17 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7406 mask 17 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7406 mask 17 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7406 mask 17 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7406 mask 17 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7406 mask 17 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7406 mask 17 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7406 mask 17 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7406 mask 17 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7406 mask 17 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7406 mask 17 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7406 mask 17 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7406 mask 17 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7406 mask 18 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7406 mask 18 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7406 mask 18 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7406 mask 18 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7406 mask 18 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7406 mask 18 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7406 mask 18 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7406 mask 18 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7406 mask 18 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7406 mask 18 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7406 mask 18 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7406 mask 18 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7406 mask 18 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7406 mask 18 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7406 mask 18 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7406 mask 18 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7406 mask 18 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7406 mask 18 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 7406 mask 18 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 7406 mask 18 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 7406 mask 18 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 7406 mask 18 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 7406 mask 18 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 7406 mask 18 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 7406 mask 18 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 7406 mask 18 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 7406 mask 18 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 7406 mask 18 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 7406 mask 18 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 7406 mask 18 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 7406 mask 18 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 7406 mask 18 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 7406 mask 19 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 7406 mask 19 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 7406 mask 19 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 7406 mask 19 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 7406 mask 19 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 7406 mask 19 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 7406 mask 19 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 7406 mask 19 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 7406 mask 19 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 7406 mask 19 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 7406 mask 19 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 7406 mask 19 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 7406 mask 19 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 7406 mask 19 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 7406 mask 19 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 7406 mask 19 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 7406 mask 19 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 7406 mask 19 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 7406 mask 19 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 7406 mask 19 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 7406 mask 19 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 7406 mask 19 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 7406 mask 19 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 7406 mask 19 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 7406 mask 19 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 7406 mask 19 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 7406 mask 20 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 7406 mask 20 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 7406 mask 20 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 7406 mask 20 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 7406 mask 20 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 7406 mask 20 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 7406 mask 20 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 7406 mask 20 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 7406 mask 20 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 7406 mask 20 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 7406 mask 20 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 7406 mask 20 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 7406 mask 20 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 7406 mask 20 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 7406 mask 20 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 7406 mask 20 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 7406 mask 20 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 7406 mask 20 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 7406 mask 20 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 7406 mask 20 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 7406 mask 20 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 7406 mask 20 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 7406 mask 20 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 7406 mask 20 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 7406 mask 21 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 7406 mask 21 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 7406 mask 21 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 7406 mask 21 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 7406 mask 21 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 7406 mask 21 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 7406 mask 21 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 7406 mask 21 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 7406 mask 21 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 7406 mask 21 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 7406 mask 21 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 7406 mask 21 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 7406 mask 21 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 7406 mask 21 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 7406 mask 21 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 7406 mask 21 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 7406 mask 21 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 7406 mask 21 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 7406 mask 22 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 7406 mask 22 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 7406 mask 22 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 7406 mask 22 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 7406 mask 22 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 7406 mask 22 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 7406 mask 22 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 7406 mask 22 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 7406 mask 22 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 7406 mask 22 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 7406 mask 22 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 7406 mask 22 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 7406 mask 22 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 7406 mask 22 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 7406 mask 22 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 7406 mask 22 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 7406 mask 22 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 7406 mask 22 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 7406 mask 23 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 7406 mask 23 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 7406 mask 23 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 7406 mask 23 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 7406 mask 23 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 7406 mask 23 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 7406 mask 23 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 7406 mask 23 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 7406 mask 23 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 7406 mask 23 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 7406 mask 23 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 7406 mask 23 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 7406 mask 23 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 7406 mask 23 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 7406 mask 23 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 7406 mask 23 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 7406 mask 24 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 7406 mask 24 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 7406 mask 24 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 7406 mask 24 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 7406 mask 24 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 7406 mask 24 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 7406 mask 24 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 7406 mask 24 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 7406 mask 24 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 7406 mask 24 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 7406 mask 24 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 7406 mask 24 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 7406 mask 25 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 7406 mask 25 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 7406 mask 25 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 7406 mask 25 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 7406 mask 25 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 7406 mask 25 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 7406 mask 25 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 7406 mask 25 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 7406 mask 25 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 7406 mask 25 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 7406 mask 25 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 7406 mask 25 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 7406 mask 26 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 7406 mask 26 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 7406 mask 26 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 7406 mask 26 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 7406 mask 26 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 7406 mask 26 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 7406 mask 26 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 7406 mask 26 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 7406 mask 26 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 7406 mask 26 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 7406 mask 26 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 7406 mask 26 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 7406 mask 27 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 7406 mask 27 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 7406 mask 27 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 7406 mask 27 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 7406 mask 27 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 7406 mask 27 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 7406 mask 27 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 7406 mask 27 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 7406 mask 28 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 7406 mask 28 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 7406 mask 28 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 7406 mask 28 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 7406 mask 28 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 7406 mask 28 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 7406 mask 28 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 7406 mask 28 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 7406 mask 28 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 7406 mask 28 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 7406 mask 29 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 7406 mask 29 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 7406 mask 29 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 7406 mask 29 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 7406 mask 29 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 7406 mask 29 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 7406 mask 30 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 7406 mask 30 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 7406 mask 30 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 7406 mask 30 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 7406 mask 30 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 7406 mask 30 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 7406 mask 30 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 7406 mask 30 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 7406 mask 31 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 7406 mask 31 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 7406 mask 31 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 7406 mask 31 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 7406 mask 31 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 7406 mask 31 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 7406 mask 32 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 7406 mask 32 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 7406 mask 32 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 7406 mask 32 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 7406 mask 32 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 7406 mask 32 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 7406 mask 33 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 7406 mask 33 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 7406 mask 33 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 7406 mask 33 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 7406 mask 33 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 7406 mask 33 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 7406 mask 34 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 7406 mask 34 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 7406 mask 34 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 7406 mask 34 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 7406 mask 35 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 7406 mask 35 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 7406 mask 35 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 7406 mask 35 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 7406 mask 36 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 7406 mask 36 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 7406 mask 36 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 7406 mask 36 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 7406 mask 37 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 7406 mask 37 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 7406 mask 37 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 7406 mask 37 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 7406 mask 38 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 7406 mask 38 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 7406 mask 38 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 7406 mask 38 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 7406 mask 39 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 7406 mask 39 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 7406 mask 40 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 7406 mask 40 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 7406 mask 40 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 7406 mask 40 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 7406 mask 41 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 7406 mask 41 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 7406 mask 42 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 7406 mask 42 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 7406 mask 43 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 7406 mask 43 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 7406 mask 43 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 7406 mask 43 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 7406 mask 44 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 7406 mask 44 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 7406 mask 45 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 7406 mask 45 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 7406 mask 46 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 7406 mask 46 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 7406 mask 47 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 7406 mask 47 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 7406 mask 48 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 7406 mask 48 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 7406 mask 50 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 7406 mask 50 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 7406 mask 51 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 7406 mask 51 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 7406 mask 52 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 7406 mask 52 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 7406 mask 54 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 7406 mask 54 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 7406 mask 56 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 7406 mask 56 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 7406 mask 57 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 7406 mask 57 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 7406 mask 60 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 7406 mask 60 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 7406 mask 62 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 7406 mask 62 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 7406 mask 65 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 7406 mask 65 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 7406 mask 67 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 7406 mask 67 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 7406 mask 71 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 7406 mask 71 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 7406 mask 75 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 7406 mask 75 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 7406 mask 80 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 7406 mask 80 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 7406 mask 85 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 7406 mask 85 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 7406 mask 92 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 7406 mask 92 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 7406 mask 101 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 7406 mask 101 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 7406 mask 113 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 7406 mask 113 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 7406 mask 131 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 7406 mask 131 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 7406 mask 160 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 7406 mask 160 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 7406 mask 218 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 7406 mask 218 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 7406 mask 222 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 7406 mask 222 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7406 mask 1 z316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 23 23 128 P 7664 ops=true :=
  PivotSteps.verify_of_pass 14 23 23 128 P 7664 ops (by decide) (by decide)
    (PivotSteps.append 7406 mask 12 7652 z0 z1 step0 (PivotSteps.append 7406 mask 12 7640 z1 z2 step1 (PivotSteps.append 7406 mask 12 7628 z2 z3 step2 (PivotSteps.append 7406 mask 12 7616 z3 z4 step3 (PivotSteps.append 7406 mask 12 7604 z4 z5 step4 (PivotSteps.append 7406 mask 12 7592 z5 z6 step5 (PivotSteps.append 7406 mask 12 7580 z6 z7 step6 (PivotSteps.append 7406 mask 12 7568 z7 z8 step7 (PivotSteps.append 7406 mask 12 7556 z8 z9 step8 (PivotSteps.append 7406 mask 12 7544 z9 z10 step9 (PivotSteps.append 7406 mask 12 7532 z10 z11 step10 (PivotSteps.append 7406 mask 12 7520 z11 z12 step11 (PivotSteps.append 7406 mask 12 7508 z12 z13 step12 (PivotSteps.append 7406 mask 12 7496 z13 z14 step13 (PivotSteps.append 7406 mask 12 7484 z14 z15 step14 (PivotSteps.append 7406 mask 12 7472 z15 z16 step15 (PivotSteps.append 7406 mask 12 7460 z16 z17 step16 (PivotSteps.append 7406 mask 12 7448 z17 z18 step17 (PivotSteps.append 7406 mask 12 7436 z18 z19 step18 (PivotSteps.append 7406 mask 12 7424 z19 z20 step19 (PivotSteps.append 7406 mask 12 7412 z20 z21 step20 (PivotSteps.append 7406 mask 12 7400 z21 z22 step21 (PivotSteps.append 7406 mask 13 7387 z22 z23 step22 (PivotSteps.append 7406 mask 13 7374 z23 z24 step23 (PivotSteps.append 7406 mask 13 7361 z24 z25 step24 (PivotSteps.append 7406 mask 13 7348 z25 z26 step25 (PivotSteps.append 7406 mask 13 7335 z26 z27 step26 (PivotSteps.append 7406 mask 13 7322 z27 z28 step27 (PivotSteps.append 7406 mask 13 7309 z28 z29 step28 (PivotSteps.append 7406 mask 13 7296 z29 z30 step29 (PivotSteps.append 7406 mask 13 7283 z30 z31 step30 (PivotSteps.append 7406 mask 13 7270 z31 z32 step31 (PivotSteps.append 7406 mask 13 7257 z32 z33 step32 (PivotSteps.append 7406 mask 13 7244 z33 z34 step33 (PivotSteps.append 7406 mask 13 7231 z34 z35 step34 (PivotSteps.append 7406 mask 13 7218 z35 z36 step35 (PivotSteps.append 7406 mask 13 7205 z36 z37 step36 (PivotSteps.append 7406 mask 13 7192 z37 z38 step37 (PivotSteps.append 7406 mask 13 7179 z38 z39 step38 (PivotSteps.append 7406 mask 13 7166 z39 z40 step39 (PivotSteps.append 7406 mask 13 7153 z40 z41 step40 (PivotSteps.append 7406 mask 13 7140 z41 z42 step41 (PivotSteps.append 7406 mask 13 7127 z42 z43 step42 (PivotSteps.append 7406 mask 13 7114 z43 z44 step43 (PivotSteps.append 7406 mask 13 7101 z44 z45 step44 (PivotSteps.append 7406 mask 13 7088 z45 z46 step45 (PivotSteps.append 7406 mask 13 7075 z46 z47 step46 (PivotSteps.append 7406 mask 13 7062 z47 z48 step47 (PivotSteps.append 7406 mask 13 7049 z48 z49 step48 (PivotSteps.append 7406 mask 13 7036 z49 z50 step49 (PivotSteps.append 7406 mask 13 7023 z50 z51 step50 (PivotSteps.append 7406 mask 13 7010 z51 z52 step51 (PivotSteps.append 7406 mask 13 6997 z52 z53 step52 (PivotSteps.append 7406 mask 13 6984 z53 z54 step53 (PivotSteps.append 7406 mask 13 6971 z54 z55 step54 (PivotSteps.append 7406 mask 13 6958 z55 z56 step55 (PivotSteps.append 7406 mask 13 6945 z56 z57 step56 (PivotSteps.append 7406 mask 13 6932 z57 z58 step57 (PivotSteps.append 7406 mask 13 6919 z58 z59 step58 (PivotSteps.append 7406 mask 13 6906 z59 z60 step59 (PivotSteps.append 7406 mask 13 6893 z60 z61 step60 (PivotSteps.append 7406 mask 13 6880 z61 z62 step61 (PivotSteps.append 7406 mask 13 6867 z62 z63 step62 (PivotSteps.append 7406 mask 14 6853 z63 z64 step63 (PivotSteps.append 7406 mask 14 6839 z64 z65 step64 (PivotSteps.append 7406 mask 14 6825 z65 z66 step65 (PivotSteps.append 7406 mask 14 6811 z66 z67 step66 (PivotSteps.append 7406 mask 14 6797 z67 z68 step67 (PivotSteps.append 7406 mask 14 6783 z68 z69 step68 (PivotSteps.append 7406 mask 14 6769 z69 z70 step69 (PivotSteps.append 7406 mask 14 6755 z70 z71 step70 (PivotSteps.append 7406 mask 14 6741 z71 z72 step71 (PivotSteps.append 7406 mask 14 6727 z72 z73 step72 (PivotSteps.append 7406 mask 14 6713 z73 z74 step73 (PivotSteps.append 7406 mask 14 6699 z74 z75 step74 (PivotSteps.append 7406 mask 14 6685 z75 z76 step75 (PivotSteps.append 7406 mask 14 6671 z76 z77 step76 (PivotSteps.append 7406 mask 14 6657 z77 z78 step77 (PivotSteps.append 7406 mask 14 6643 z78 z79 step78 (PivotSteps.append 7406 mask 14 6629 z79 z80 step79 (PivotSteps.append 7406 mask 14 6615 z80 z81 step80 (PivotSteps.append 7406 mask 14 6601 z81 z82 step81 (PivotSteps.append 7406 mask 14 6587 z82 z83 step82 (PivotSteps.append 7406 mask 14 6573 z83 z84 step83 (PivotSteps.append 7406 mask 14 6559 z84 z85 step84 (PivotSteps.append 7406 mask 14 6545 z85 z86 step85 (PivotSteps.append 7406 mask 14 6531 z86 z87 step86 (PivotSteps.append 7406 mask 14 6517 z87 z88 step87 (PivotSteps.append 7406 mask 14 6503 z88 z89 step88 (PivotSteps.append 7406 mask 14 6489 z89 z90 step89 (PivotSteps.append 7406 mask 14 6475 z90 z91 step90 (PivotSteps.append 7406 mask 14 6461 z91 z92 step91 (PivotSteps.append 7406 mask 14 6447 z92 z93 step92 (PivotSteps.append 7406 mask 14 6433 z93 z94 step93 (PivotSteps.append 7406 mask 14 6419 z94 z95 step94 (PivotSteps.append 7406 mask 14 6405 z95 z96 step95 (PivotSteps.append 7406 mask 15 6390 z96 z97 step96 (PivotSteps.append 7406 mask 15 6375 z97 z98 step97 (PivotSteps.append 7406 mask 15 6360 z98 z99 step98 (PivotSteps.append 7406 mask 15 6345 z99 z100 step99 (PivotSteps.append 7406 mask 15 6330 z100 z101 step100 (PivotSteps.append 7406 mask 15 6315 z101 z102 step101 (PivotSteps.append 7406 mask 15 6300 z102 z103 step102 (PivotSteps.append 7406 mask 15 6285 z103 z104 step103 (PivotSteps.append 7406 mask 15 6270 z104 z105 step104 (PivotSteps.append 7406 mask 15 6255 z105 z106 step105 (PivotSteps.append 7406 mask 15 6240 z106 z107 step106 (PivotSteps.append 7406 mask 15 6225 z107 z108 step107 (PivotSteps.append 7406 mask 15 6210 z108 z109 step108 (PivotSteps.append 7406 mask 15 6195 z109 z110 step109 (PivotSteps.append 7406 mask 15 6180 z110 z111 step110 (PivotSteps.append 7406 mask 15 6165 z111 z112 step111 (PivotSteps.append 7406 mask 15 6150 z112 z113 step112 (PivotSteps.append 7406 mask 15 6135 z113 z114 step113 (PivotSteps.append 7406 mask 15 6120 z114 z115 step114 (PivotSteps.append 7406 mask 15 6105 z115 z116 step115 (PivotSteps.append 7406 mask 15 6090 z116 z117 step116 (PivotSteps.append 7406 mask 15 6075 z117 z118 step117 (PivotSteps.append 7406 mask 15 6060 z118 z119 step118 (PivotSteps.append 7406 mask 15 6045 z119 z120 step119 (PivotSteps.append 7406 mask 15 6030 z120 z121 step120 (PivotSteps.append 7406 mask 15 6015 z121 z122 step121 (PivotSteps.append 7406 mask 16 5999 z122 z123 step122 (PivotSteps.append 7406 mask 16 5983 z123 z124 step123 (PivotSteps.append 7406 mask 16 5967 z124 z125 step124 (PivotSteps.append 7406 mask 16 5951 z125 z126 step125 (PivotSteps.append 7406 mask 16 5935 z126 z127 step126 (PivotSteps.append 7406 mask 16 5919 z127 z128 step127 (PivotSteps.append 7406 mask 16 5903 z128 z129 step128 (PivotSteps.append 7406 mask 16 5887 z129 z130 step129 (PivotSteps.append 7406 mask 16 5871 z130 z131 step130 (PivotSteps.append 7406 mask 16 5855 z131 z132 step131 (PivotSteps.append 7406 mask 16 5839 z132 z133 step132 (PivotSteps.append 7406 mask 16 5823 z133 z134 step133 (PivotSteps.append 7406 mask 16 5807 z134 z135 step134 (PivotSteps.append 7406 mask 16 5791 z135 z136 step135 (PivotSteps.append 7406 mask 16 5775 z136 z137 step136 (PivotSteps.append 7406 mask 16 5759 z137 z138 step137 (PivotSteps.append 7406 mask 16 5743 z138 z139 step138 (PivotSteps.append 7406 mask 16 5727 z139 z140 step139 (PivotSteps.append 7406 mask 16 5711 z140 z141 step140 (PivotSteps.append 7406 mask 16 5695 z141 z142 step141 (PivotSteps.append 7406 mask 16 5679 z142 z143 step142 (PivotSteps.append 7406 mask 16 5663 z143 z144 step143 (PivotSteps.append 7406 mask 17 5646 z144 z145 step144 (PivotSteps.append 7406 mask 17 5629 z145 z146 step145 (PivotSteps.append 7406 mask 17 5612 z146 z147 step146 (PivotSteps.append 7406 mask 17 5595 z147 z148 step147 (PivotSteps.append 7406 mask 17 5578 z148 z149 step148 (PivotSteps.append 7406 mask 17 5561 z149 z150 step149 (PivotSteps.append 7406 mask 17 5544 z150 z151 step150 (PivotSteps.append 7406 mask 17 5527 z151 z152 step151 (PivotSteps.append 7406 mask 17 5510 z152 z153 step152 (PivotSteps.append 7406 mask 17 5493 z153 z154 step153 (PivotSteps.append 7406 mask 17 5476 z154 z155 step154 (PivotSteps.append 7406 mask 17 5459 z155 z156 step155 (PivotSteps.append 7406 mask 17 5442 z156 z157 step156 (PivotSteps.append 7406 mask 17 5425 z157 z158 step157 (PivotSteps.append 7406 mask 17 5408 z158 z159 step158 (PivotSteps.append 7406 mask 17 5391 z159 z160 step159 (PivotSteps.append 7406 mask 17 5374 z160 z161 step160 (PivotSteps.append 7406 mask 17 5357 z161 z162 step161 (PivotSteps.append 7406 mask 17 5340 z162 z163 step162 (PivotSteps.append 7406 mask 18 5322 z163 z164 step163 (PivotSteps.append 7406 mask 18 5304 z164 z165 step164 (PivotSteps.append 7406 mask 18 5286 z165 z166 step165 (PivotSteps.append 7406 mask 18 5268 z166 z167 step166 (PivotSteps.append 7406 mask 18 5250 z167 z168 step167 (PivotSteps.append 7406 mask 18 5232 z168 z169 step168 (PivotSteps.append 7406 mask 18 5214 z169 z170 step169 (PivotSteps.append 7406 mask 18 5196 z170 z171 step170 (PivotSteps.append 7406 mask 18 5178 z171 z172 step171 (PivotSteps.append 7406 mask 18 5160 z172 z173 step172 (PivotSteps.append 7406 mask 18 5142 z173 z174 step173 (PivotSteps.append 7406 mask 18 5124 z174 z175 step174 (PivotSteps.append 7406 mask 18 5106 z175 z176 step175 (PivotSteps.append 7406 mask 18 5088 z176 z177 step176 (PivotSteps.append 7406 mask 18 5070 z177 z178 step177 (PivotSteps.append 7406 mask 18 5052 z178 z179 step178 (PivotSteps.append 7406 mask 19 5033 z179 z180 step179 (PivotSteps.append 7406 mask 19 5014 z180 z181 step180 (PivotSteps.append 7406 mask 19 4995 z181 z182 step181 (PivotSteps.append 7406 mask 19 4976 z182 z183 step182 (PivotSteps.append 7406 mask 19 4957 z183 z184 step183 (PivotSteps.append 7406 mask 19 4938 z184 z185 step184 (PivotSteps.append 7406 mask 19 4919 z185 z186 step185 (PivotSteps.append 7406 mask 19 4900 z186 z187 step186 (PivotSteps.append 7406 mask 19 4881 z187 z188 step187 (PivotSteps.append 7406 mask 19 4862 z188 z189 step188 (PivotSteps.append 7406 mask 19 4843 z189 z190 step189 (PivotSteps.append 7406 mask 19 4824 z190 z191 step190 (PivotSteps.append 7406 mask 19 4805 z191 z192 step191 (PivotSteps.append 7406 mask 20 4785 z192 z193 step192 (PivotSteps.append 7406 mask 20 4765 z193 z194 step193 (PivotSteps.append 7406 mask 20 4745 z194 z195 step194 (PivotSteps.append 7406 mask 20 4725 z195 z196 step195 (PivotSteps.append 7406 mask 20 4705 z196 z197 step196 (PivotSteps.append 7406 mask 20 4685 z197 z198 step197 (PivotSteps.append 7406 mask 20 4665 z198 z199 step198 (PivotSteps.append 7406 mask 20 4645 z199 z200 step199 (PivotSteps.append 7406 mask 20 4625 z200 z201 step200 (PivotSteps.append 7406 mask 20 4605 z201 z202 step201 (PivotSteps.append 7406 mask 20 4585 z202 z203 step202 (PivotSteps.append 7406 mask 20 4565 z203 z204 step203 (PivotSteps.append 7406 mask 21 4544 z204 z205 step204 (PivotSteps.append 7406 mask 21 4523 z205 z206 step205 (PivotSteps.append 7406 mask 21 4502 z206 z207 step206 (PivotSteps.append 7406 mask 21 4481 z207 z208 step207 (PivotSteps.append 7406 mask 21 4460 z208 z209 step208 (PivotSteps.append 7406 mask 21 4439 z209 z210 step209 (PivotSteps.append 7406 mask 21 4418 z210 z211 step210 (PivotSteps.append 7406 mask 21 4397 z211 z212 step211 (PivotSteps.append 7406 mask 21 4376 z212 z213 step212 (PivotSteps.append 7406 mask 22 4354 z213 z214 step213 (PivotSteps.append 7406 mask 22 4332 z214 z215 step214 (PivotSteps.append 7406 mask 22 4310 z215 z216 step215 (PivotSteps.append 7406 mask 22 4288 z216 z217 step216 (PivotSteps.append 7406 mask 22 4266 z217 z218 step217 (PivotSteps.append 7406 mask 22 4244 z218 z219 step218 (PivotSteps.append 7406 mask 22 4222 z219 z220 step219 (PivotSteps.append 7406 mask 22 4200 z220 z221 step220 (PivotSteps.append 7406 mask 22 4178 z221 z222 step221 (PivotSteps.append 7406 mask 23 4155 z222 z223 step222 (PivotSteps.append 7406 mask 23 4132 z223 z224 step223 (PivotSteps.append 7406 mask 23 4109 z224 z225 step224 (PivotSteps.append 7406 mask 23 4086 z225 z226 step225 (PivotSteps.append 7406 mask 23 4063 z226 z227 step226 (PivotSteps.append 7406 mask 23 4040 z227 z228 step227 (PivotSteps.append 7406 mask 23 4017 z228 z229 step228 (PivotSteps.append 7406 mask 23 3994 z229 z230 step229 (PivotSteps.append 7406 mask 24 3970 z230 z231 step230 (PivotSteps.append 7406 mask 24 3946 z231 z232 step231 (PivotSteps.append 7406 mask 24 3922 z232 z233 step232 (PivotSteps.append 7406 mask 24 3898 z233 z234 step233 (PivotSteps.append 7406 mask 24 3874 z234 z235 step234 (PivotSteps.append 7406 mask 24 3850 z235 z236 step235 (PivotSteps.append 7406 mask 25 3825 z236 z237 step236 (PivotSteps.append 7406 mask 25 3800 z237 z238 step237 (PivotSteps.append 7406 mask 25 3775 z238 z239 step238 (PivotSteps.append 7406 mask 25 3750 z239 z240 step239 (PivotSteps.append 7406 mask 25 3725 z240 z241 step240 (PivotSteps.append 7406 mask 25 3700 z241 z242 step241 (PivotSteps.append 7406 mask 26 3674 z242 z243 step242 (PivotSteps.append 7406 mask 26 3648 z243 z244 step243 (PivotSteps.append 7406 mask 26 3622 z244 z245 step244 (PivotSteps.append 7406 mask 26 3596 z245 z246 step245 (PivotSteps.append 7406 mask 26 3570 z246 z247 step246 (PivotSteps.append 7406 mask 26 3544 z247 z248 step247 (PivotSteps.append 7406 mask 27 3517 z248 z249 step248 (PivotSteps.append 7406 mask 27 3490 z249 z250 step249 (PivotSteps.append 7406 mask 27 3463 z250 z251 step250 (PivotSteps.append 7406 mask 27 3436 z251 z252 step251 (PivotSteps.append 7406 mask 28 3408 z252 z253 step252 (PivotSteps.append 7406 mask 28 3380 z253 z254 step253 (PivotSteps.append 7406 mask 28 3352 z254 z255 step254 (PivotSteps.append 7406 mask 28 3324 z255 z256 step255 (PivotSteps.append 7406 mask 28 3296 z256 z257 step256 (PivotSteps.append 7406 mask 29 3267 z257 z258 step257 (PivotSteps.append 7406 mask 29 3238 z258 z259 step258 (PivotSteps.append 7406 mask 29 3209 z259 z260 step259 (PivotSteps.append 7406 mask 30 3179 z260 z261 step260 (PivotSteps.append 7406 mask 30 3149 z261 z262 step261 (PivotSteps.append 7406 mask 30 3119 z262 z263 step262 (PivotSteps.append 7406 mask 30 3089 z263 z264 step263 (PivotSteps.append 7406 mask 31 3058 z264 z265 step264 (PivotSteps.append 7406 mask 31 3027 z265 z266 step265 (PivotSteps.append 7406 mask 31 2996 z266 z267 step266 (PivotSteps.append 7406 mask 32 2964 z267 z268 step267 (PivotSteps.append 7406 mask 32 2932 z268 z269 step268 (PivotSteps.append 7406 mask 32 2900 z269 z270 step269 (PivotSteps.append 7406 mask 33 2867 z270 z271 step270 (PivotSteps.append 7406 mask 33 2834 z271 z272 step271 (PivotSteps.append 7406 mask 33 2801 z272 z273 step272 (PivotSteps.append 7406 mask 34 2767 z273 z274 step273 (PivotSteps.append 7406 mask 34 2733 z274 z275 step274 (PivotSteps.append 7406 mask 35 2698 z275 z276 step275 (PivotSteps.append 7406 mask 35 2663 z276 z277 step276 (PivotSteps.append 7406 mask 36 2627 z277 z278 step277 (PivotSteps.append 7406 mask 36 2591 z278 z279 step278 (PivotSteps.append 7406 mask 37 2554 z279 z280 step279 (PivotSteps.append 7406 mask 37 2517 z280 z281 step280 (PivotSteps.append 7406 mask 38 2479 z281 z282 step281 (PivotSteps.append 7406 mask 38 2441 z282 z283 step282 (PivotSteps.append 7406 mask 39 2402 z283 z284 step283 (PivotSteps.append 7406 mask 40 2362 z284 z285 step284 (PivotSteps.append 7406 mask 40 2322 z285 z286 step285 (PivotSteps.append 7406 mask 41 2281 z286 z287 step286 (PivotSteps.append 7406 mask 42 2239 z287 z288 step287 (PivotSteps.append 7406 mask 43 2196 z288 z289 step288 (PivotSteps.append 7406 mask 43 2153 z289 z290 step289 (PivotSteps.append 7406 mask 44 2109 z290 z291 step290 (PivotSteps.append 7406 mask 45 2064 z291 z292 step291 (PivotSteps.append 7406 mask 46 2018 z292 z293 step292 (PivotSteps.append 7406 mask 47 1971 z293 z294 step293 (PivotSteps.append 7406 mask 48 1923 z294 z295 step294 (PivotSteps.append 7406 mask 50 1873 z295 z296 step295 (PivotSteps.append 7406 mask 51 1822 z296 z297 step296 (PivotSteps.append 7406 mask 52 1770 z297 z298 step297 (PivotSteps.append 7406 mask 54 1716 z298 z299 step298 (PivotSteps.append 7406 mask 56 1660 z299 z300 step299 (PivotSteps.append 7406 mask 57 1603 z300 z301 step300 (PivotSteps.append 7406 mask 60 1543 z301 z302 step301 (PivotSteps.append 7406 mask 62 1481 z302 z303 step302 (PivotSteps.append 7406 mask 65 1416 z303 z304 step303 (PivotSteps.append 7406 mask 67 1349 z304 z305 step304 (PivotSteps.append 7406 mask 71 1278 z305 z306 step305 (PivotSteps.append 7406 mask 75 1203 z306 z307 step306 (PivotSteps.append 7406 mask 80 1123 z307 z308 step307 (PivotSteps.append 7406 mask 85 1038 z308 z309 step308 (PivotSteps.append 7406 mask 92 946 z309 z310 step309 (PivotSteps.append 7406 mask 101 845 z310 z311 step310 (PivotSteps.append 7406 mask 113 732 z311 z312 step311 (PivotSteps.append 7406 mask 131 601 z312 z313 step312 (PivotSteps.append 7406 mask 160 441 z313 z314 step313 (PivotSteps.append 7406 mask 218 223 z314 z315 step314 (PivotSteps.append 7406 mask 222 1 z315 z316 step315 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7406

namespace Friedland.Binary.Ex6776
def P : Array Point := #[(2202,2387415,3554395),(13145,3203503,264690),(4180,494587,2078006),(12468,1885303,1980741),(10676,1592222,3308146),(3440,393676,2046220),(465,3746844,3505453),(6387,1815157,2547780),(12490,3217693,8834),(11401,1868090,1117072),(11822,3363104,959499),(9686,3964753,428772),(14769,1331397,128304),(366,106728,2724394),(8871,38609,3939078),(14439,1598887,2879322),(3549,4064452,1770486),(11893,121806,2213039),(3633,3203195,1836634),(15388,2079588,2318862),(3819,1449973,968325),(11090,917635,3191647),(7531,3994003,1215433),(15180,90135,1745586),(13723,3843115,2333939),(15110,2693978,419432),(3046,2639698,4163029),(11857,3606878,1243152),(1981,3116984,1395425),(14674,3026125,4082116),(11653,2100507,3927717),(15847,1770446,2129521),(13600,3817593,2811466),(3111,1272420,1191851),(9627,4082952,3701386),(8182,3549210,3946478),(8279,1649845,2470455),(13981,144812,2014218),(3978,3119433,3344556),(6624,1737759,2788137),(2835,1539829,2301829),(14463,2948767,3254099),(11051,3096301,1571619),(1417,1841139,2784003),(8331,452697,3265025),(2683,2184975,3523013),(6444,1554085,2053924),(12006,124047,1968472),(713,1294067,2950199),(13899,4123789,2578704),(9719,2425046,1650877),(10604,714497,707136),(8229,951845,4119128),(202,3231809,836833),(8842,3859123,3608317),(8984,973818,1696407),(8418,1442111,3994938),(13885,2423448,1481740),(7523,3815790,1129440),(10801,2298464,2554100),(15682,3059327,23946),(6287,3286889,3594306),(13443,4004077,3716907),(15376,3105897,2149581),(13257,542112,2175495),(12737,2354506,861868),(6982,3983412,235399),(7883,3649088,1529814),(9339,2325328,838188),(15418,2116952,1733926),(7946,3411444,1496486),(6790,1451557,6647),(8823,2265384,2615105),(12886,2568812,1388892),(7507,2515976,117336),(13183,963034,2664940),(2904,2310040,2451407),(2962,3611333,384205),(13082,2311184,3343270),(13948,3424387,3904688),(4183,136144,3530534),(15460,2823243,295504),(1364,3640984,70006),(7422,61069,3163115),(12380,1179425,1046728),(4402,459229,3344068),(10237,774312,1444615),(4757,291569,702422),(2616,1070454,2211994),(15597,705252,2754218),(4472,2718760,2984625),(4825,1907157,2947026),(5276,2082446,1987140),(1871,99131,1308644),(6334,1440083,1765461),(13045,788695,1083896),(1782,1063081,3774113),(11963,2139582,4096738),(3426,4049867,2540275),(7073,3426913,4091768),(342,945288,74930),(6510,614306,148169),(11778,4026085,672044),(7302,2955331,2123616),(11112,1789563,2284647),(13636,925263,4097735),(15985,2645649,3346262),(11388,2166776,1890982),(3657,2197377,2720034),(503,1656323,2830747),(9435,3369644,1347403),(10811,2646388,1788030),(964,3093095,1252445),(2060,4059681,889745),(14345,198979,1285079),(1159,3600871,320639),(5085,3846917,3939662),(4881,3119900,663570),(6819,2369534,1058467),(2137,35569,2351819),(14397,3567368,159034)]
def ops : ℕ := 0x2000001001bffe003002001400e008005002401800b007003c0220100068050026015fff805803001200c805c03401f00e806c03801e0108080046022013009404802801380ac05202e01680b005403101780c006603401900d407e036fff80dc07403801d80e407803e020010807a045024010c082044023013008e04b025012409c04d02881400a8052fff814c09e05502b01680b205702c016c0c005c02f017c0c205d03281980c406303201ac0ce06803681b00e006903701c80dffff03981a80ea07603881d00ee07e03c81e00f408004081f40f607f03e020810a083fff821010c08a0438220116089047823411c09004b0230128091049025412609704c026413c09d04d027014009b04f82841460a4053028814e0a905502a3ffe0a505582b015a0ae05782c01620b305902d016c0b505b82e01740b905e82efffe0bf06082f01800be061030c1880c606283281900c7064833019a0ce067832c1a00d206a83441a80d906b034c1b00da06b83741b80db06f0387ffe0df070038c1c80e507403981c40e707503a41da0eb07603b81de0f007883cc1e80f6fff83c81ee0f507c03f01f60fa07c83f41fe0fe08004042041030820424210105087841820e10b085043021c110089043422211308a045822a11808b8468233fff08d848823811d091847c23c12009284902581260940484256129097049fffe12a09684bc26013309a04c426413809a84dc27213a09b04ec27a13c09f05102861410a2851c28c1480a004fc2841490a685382a014f0a5052c2a5fff0aa05302a61510aa85582b41590ab85702b015b0af05802c41630b2859c2c21660b605a02d6171fff85bc2c81690b505d82da1770be07943cc1e40f387a43d01eb0f607a83da1f10f707bc3e01f30f907d43e81f80fb87d83f616e0fc87f7ffe1fa0ff07f04042000ff88044062051020830410207103082441620d105084bffe210107084442620f10b885042a21610e086043221a10d887444421f10f088044622111208a044c227114889445422d11608bc45622e11805e0463fff11988d846823211a88e446e23811d88f047424311e88f847e2411200910484245fff892c48c248123893049224d125093c49c25212b09504b025712889404a625512c896c4b825d12d09784c225f13009884c826313289984ce1791347ffc4d226a13589b44dc27013609bc4e427513b09cc4e227a13a09ec4fc27813b89f3ffe27f13c89f45042811418a1050c2851400a305102871458a245142911468a3c5202931490a3852829914a8a5c53429614e8a6053629c14f05ec541fff14f8a905422a51510a8c54c2a71540aa85522ac1578ac05562b71568ab85622b2fff8acc56a2b915a0ad85742b815e0aec57a2c01618b0857e2c11628af85882cc1638b385902c61678b2c59a2c91680b485942d116a0b545a617dfff8b605ac2d716d0b645b62dc16f8b745c02de1738b8c5c22e21720b985d22e51758bb05d1fff1750bb45de2f01770bc85e22f317a0be05ea2f617b8be45f82fa17e8bec6002ff17f0c086123011818c106103061828c2860e30b18705fbffe30c1878c3462231318a0c4062a3161890c5c63031c18c8c6c63e31d18f0c68640322fff8c8c6423251920c9c6503261958cb865232d1950cc465e33319a0cb06643361980cd467233e19c0ce867633c1a00cdc68433d19f8d1469017a1a27ffc68e3491a50d2c69c3461a80d5469a34c1a78d446a435a1ad8d4c6ba35f1b00d73ffe3621e40f247943cb1e68f407a43ce1e60f447a83d51e78f587a63d71ec8f607b83da1ed8f7c7ba3e21ef0f847ca3e01f30f8c7ce3e91af05ffffe3e81f50f907d63ee1f78fb07da3f01f88fd87e43f41f98fd47ee3f81fd0fec7f83f9fff8ff87fa4012010ffc80040620190288084082039044812405206905081640c207104081e413209106482a41620b906083841a20d90746c6180fff907885041f2111080842423214909484c42421390b485442b21890b885842f21810c886a433fff90d086c43721c10e487643a21e10f488643e21f9110880441221111c88c445224112489844b225114489a44f229114c8a84501b08607ffe44e22a91588b245822d115c8bc45c22e917c8b646023091888c646423291988d04692357ffc8ce46c23691c08dc46f23891cc8d647423911d88ea47a23b91f88f247823d91f08fa47f2401204904484241921490c488245121c6ce183fff923c91648c244923891a491248124892649624a125c93049524c927093449b24e927fffe4a325092789404a4252929894e4a225412a49544ad25592b89584b125992bc9644b025b12d49684b725c92e09784ba25e92ec97e4be1b286089844c0fff930c98a4c1263131098e4c826493309944cb267933499c4d026a13489a24d6fff93609a64d526b93689b64d926e13749bc4df270138c9cc4e527113909c24e727593a49d84e827693a89de4ee27813cc9e24f527913d06c818427b13e09ee4fafff93ec9f84fe27c93fca004fd2821404a125022829418a0650b2839434a1050cfff9428a1e50e288944ca2a5142881468a2451728c9460a3851d28b146ca3c520291147ca485232941498a4252929514b0a5652d1b3061ca5c53029894bca69fff29994c8a725352a014d8a7c53f29b950ca845442a09514a8c5482a5152fffe5492a616b0a8e5ae2a796b4b625af2d916c0b665b42db16e8b6e5b52dc16ecb865b92de16f4b7c5c02df9710b845c52e095346d0185fff9718b8e5c92e59720b945cd2e6173cb9c5d02e89748ba85d52eb974cbb05da2ec976fffe5df2ee1758bc25dd2ef1780bc65e42f11794bcc5e82f397a4bd45eb2f617b4bdc5ef2f917c0be25f42f997d8bea5f72fc97e0bf454e1b4861bffe5fb2ff97f0bfc6002fe9804c0660b3011818c186053039820c086093051834c1c60ffff9850c226123081854c2661730d9858c3861930c1868c3a61f3119884c406243111878c4a62631418a8c5262731618c0c5662d31915506e018cfff98b8c5e63331898d0c6a63631b98e0c7663931d18f0c7a64431f98f8c80645321190fffe6473209918c90649325193cc9664e3261934ca465032b1944ca865332c9954cae65f32d1960cba65b32e1980cbc662332199ccca5551b58637ffe6613319998cd066c33499accd466d33719cccde67033919c4cec67433d19d4cee67933c7ffccf667d33f19fcd0067c3409a0cd086853411a18d106893451a1cd1868b3471a34d1e6903491a58d2869134a9a64d2669a34c15406d818834bfffcd3669d34e1a78d3e6a03529a8cd426a43531aa8d446a73549aacd506ac3569abcd5c6b0fff9accd626b235a1ad4d6e6b935b1ae0d766bc35d1af4d7c6c035f9b10d846c13629b0cd966c73649b34d906ca3631b30d9c5571b9863cd9ffff3681b48da86d13699b58db06d936b9b54db46db36e1b78dc06dd36f9b84dc46e3373fffcdca6e63741ba4dc86ea3759bb4dd86ef3771bc8de86f03789bccdee6f537b1be0df46f937e1becdfe6fe3811c00dfa70438295586e218e380fffce147033861c18e0e7083871c44e1a70f3881c50e2471338a9c58e3071738c9c74e4671a38d9c88e49fff3941c94e4c7293939ca8e5672d3989cb0e5c7333981cbce6873a3c81e58f247943c99e54f2e7913cc1e68e385381aa05c0f33fff3cd9e7cf4279c3cf1e80f4679d3d31e90f447a53d39ea0f527aa3d69eb0f567b13d77ffcf607b23d99ed0f6a7b73db1ebcf727bb3dd1ef4f707bc3df9ef8f867c03e09f18f8e7c23e21f14f907c93e51f2cf9c7cc39915606e8190fff9f40f9a7d13e99f48fa87cf3ed9f64fac7d73ec1f70faa7da3ee9f78fbe7e03f09f88fc7fff3f31f9cfc87e53f41fa8fd87eb3f69fa4fdc7ef3f81fc4fe67f73fb1fd0fe47f53fd1fe4ff87fb3fc1ff8ffe8003fea008e6a5511b68627ffe803400a015008806404201d01280a407a03101a80e40aa02d0228134082049028818fffa05902e81b40ca06903c81c40ea07d0428204112095046824413209d05682c41420a506082d41720a906482f418a0cd06883739c95646ea191fffa0d507283641c20e907683d41e20fd07c842420210508a843424211908884c423a12909284bfffa13d09a84e42821450a8852429a1550ac85742ca1610b685a43221750bc85c42fa1810c6865430a1890cc86943421a8e7a55b1bb864fffe86743621b50dc86b437a1cd0e4874438a1d50e087743c21d90f887b43ca1f90fa87a4417ffd0fe880441a21110c8814452215110889443a23111c88b446a23d120895448a24912689444b226113e89744d226513689c39c15686e419244f2287ffe89d45022891488a5453228d14e8a8454a2b115e8aa456a2b91568b0458a2c91728b4459fffd16a8b645c22dd1748c145da2f117c8bd45fa3091808c3464a31518e8c646423291888cb466233519e8ce469a340e7e55c1bb06511a5fff46a23611ac8d146aa3691ae8d946da3791b88df46ea3811c28e2471a3991d08e4472a3abffe8e7474a3ad1e28ee47623c11f08f247a23dd1ea8f347b23e51f48fb47ea3f11fe8fe483a401202909483242921690839f15746f2195fffa43d21890e486a44122291248a244d22a91648e246122e91948fa47523c920490a5d12ea9764917ffd2f09244bd25ed2fa97c4bba5e52fe97e4c0a6093009844c2a61d3069884c7a61931298e4c6262931a9904c9248ce7855e1bd065932a98bfffa6453269974ca265933099a4cca66d33899e4cea6853469a04cfa68934e9a44d37ffd34a9ab4d526b13509ae4d7a6a535a9b14d826d13649b34daa6d936e9b84dda6e53749be4dea6fd3829c54e226f138092639d95846fa199fffa7093869c64e3a7253909ca4e5a73539c9cc4e7a7453a89d64e9275d3a09d34eca76d3aa9da4efa7893b89d8fffa7753bc9e44f027853ca9e84f1a7b13cc9e74f4a7a93de9eb4f9a7b93e09ed4fa27d53ec9f24f8a3b4e125251a085753ee9f84fda7e53f5fff4ff27f14029fd4ffa801404a03502281940ea0a504282540aa12fffa82d418a0d507283d420a13508a85942ea1450aa861432a1b50d287143aa1f5102889446a1e510a895450a2451328a94569253a015806f8198516289d453fff516a8c145ca31519a8bd464a3451b28e546aa3851da8dd47ea3d51f28ebffea45520a8f1486a40523a909488a465242929492a4b526a939498a54527a9414a4a5152b294d4b0a5552ba9694bea5c52da49ce8655f1bd865fffe36a53029654c6a5d530a9914c4a6552f299d4d0a6953529b14cca6d535a9c14dca7153929bd4e6378fffa9d14eca7553ba9e14f2a7c53d29ed4faa7f53f2a01502a82541aa1150aa875432a21514a89545aa3151a91b39b954c6de18bfffaa41524a8e548aa4d528a8f54b2a5552ea9854d2a6d532a9d54f2a81538aa15512a7fffeaa6551aa9154aaa7556aaa5550aaa555aab155cab65582abd562ab2559aae1568aba55baaf5576ab955aab0557cabf55e24a0e885651c08677ffeac35612b01588ac65642b1558eac95652b2d598acd567ab395a4ad656aab515a0ad7fffab655b4ad856e2b6d5baade570ab815c6ae45712bad5caaec576abbd5d4af05772bc95e2af557b2bcd5eeaf457dabe55f09293a2959070019c57d2bf55f9fff5ad2bfd602b025ac2d756b6b5f5ae2d656c2b5e5b02d896ccb655b3ad8fffeb685b5ad916d2b6c5b6adc16deb725b52db96e2b775baadd16f6b735bc2dd96f4b795c02df16fab7f5c0ae1170ab87581a4b0e845661c1067bffeb865bf2e09706b885c4ae29718b8b5c7ae3571cb925c82e4d722b945cdae55730b96fffae65740b9c5cd2e5d73ab9e5d12e8573eba45d2ae8d74cba75d4aea1758baa5d5aeb575ebae5d8aec9760bb35da2ed560892a3a095886fc19afffaee9770b055db2edd772bbb5df2f09778bbf5deaf01782bc45e2af0d78cbc85e3af25600bcefffaf35796bca5ea2f4179ebd15e92f55798bd35eb2f5d7b0bd95ee2f697bebde5f2af857c6be25f02f6d7babe658324b4ea056c1c406917c8b085f3afa9617fff5f42fa57d6bee5f6afc57d8bef5f82fc97e6bf45fbafe57eabf8fffac1d7f4b0c5fdaff5800bf65ff2ff1804c035ffb011802c05603301d81cc08604b02981ac0f605b031822c1260a304161492e3a4159c70619f609fffd82ac1660c3065834c1760eb07d842c1b60f3071846c20612b09984ec2461130abffec2861630a5856c2d617b0c1864c3161730d9868c3361ab0dd872c3861db0fd878c3d61f30e988ec416213101888c43584a4c8e9456a1c3068bffec4a622b119892c486263135896c4f62931398a0c53628b1598aec5462ab1658b4c5cfffb1618b6c6062f31758bec61631b1898ccc65632319d8d2c6a636b1a18d6c6c638b1b98dec70639b1d18e4c7663bb1e561a9353a715b47121a563c31d5900c7c63db2098f4c7d63ffffd906c84640b1f990ac86643b221912c8a646b22d919fff647323d924c90648b24d928c9564b325d932c9c64f3269930c9d64fb281942c9b652b28d94cca465132a1954ca958824dcea656f1c5869d94ffff657b2b5956cac65732c1964cb165a32cd96acb665c32ed974cb965e32f997acbffffb305980cc5661330d99ecc8662331999ccd066933459a6cd466b33559aecd966d33619b6cdc66eb3999becde670b39d62292f3a795ac70e1a35877ffd9c8ce5589b4f5a78ce869fb3ada82d4269f3501a86d466a2b511a8ed486a53543ffeb1258b352da9ad516a73525ab4d4c6a93551aaad536ab3561aaed5b6afb575ab2d5c6b13581abcd616b2359dad2ce958da4e0ea85701c606a1ad6d63fffb5a9adad666b435bdad8d706b735c5aecd726ba35cdaeed7a6bab5e1af2d7cfffb5f5afed7e6c03605b04d836c23619b0ad896c3b631b14d886c6b639b1ed936c5b641b2ad946cc3685b24d966ccb3a96309343a895c471a1a96cbfffdb34d9c6cdb675b3cd9f6d03689b4cdaa6d2368db4ada86d5b6a5b5adac6d7b6bbffedb06d936ddb62db66d9b6d1b6adb86dcb6e9b78dbf6ddb6f9b8edc06e0b70db84dc46e33721b8adc96e53735b96cf058e24e4e8c5741c806b1b9cdd06ea3747ffedd26e6373dbaaddc6eb375dbb0dd96ed376dbbade46efb781bbcde1fffb789bc6de56f337a1bcedea6f637b5bdedeb6f9b7b9be0df16fa37c9beadf76fb37e1bf4dfb6fcb7f9bf8dfd700b3b162e9363a915b87141a67023817ffee07701b801c04e067043825c14e0b7063841c1ce16706b849c22e0f709b873ffee1870bb851c3ae1a70cb86dc3ee20710b889c3ce24711b899c4ae2771438a9c52e2c716b8bdc5ce30718b8d9c64cef58ca4cceaa5721c706abffee3871ab8cdc68e3771cb8e9c76e3c7213911c7ae3e71fb919c86e45724b901c8ee4a725b923ffee4c726b93dca0e52728b939ca6e5472cb955cace5c72c3969cb6e5d72f3981cc2e5f731398dcc8e65733b3d963493d3ac15d47221adfffb999cd0e693acb9a9ce0e6c735b9d1ce2e7573939d9ce6e7773cb9e1cf6e7a73fba07ffe75673e39f9d00e827423a15d0ce89743ba29d18e88746ba2dd1ce90747ba49d26e9474aba71d2ee9d74fba45d3ccee58ea4e8eb85781ca06c3ffee96750ba89d40ea3752bad5d64eb47533c89e42f20791bc95e48f26793bca5e50f2dfffbca9e56f2c79d3cbde64f33798bcede5cf3679bbcc1e78f3879cbcf5e7cf3f7a03d0de8cf447a0bd25e8af47759b3d164493c3ad15d87241aefffb3b5e84f487a63d35ea0f4e7a7bd49ea6f517aa3d55eaef587ad3d59eb6f5d7ae3d67ffecf17af3d7decaf647b13d9dec6f667b43da5ed4f6b7b7bdb1edaf707b8bdb9ee6f727ba3de1ef2f7a7babdf9d6ccfb58f24f8ebe57b1cb86cdd72f7b7be3dfdefaf807c27ffdf06f827c33e05f0ef887c53e25f16f857c7be4df20f8efffbae9f28f917c93e5df2af967cc3e69f36f997ce3e75f40f9e7cfbe85f54fa47d3beb1f4afa97d33ea1f62fab75db3f964093f3ad95dc7261affffbeb5f5cfaf7d9bec9f60fb47dabeddf6cfbb7debefdf74fbc7df3f19f82fc27e1bf17ffefc07e23f29f8efc87e5bf31f9afd27ea3f25fa6fd07e8bf55facfd87edbf69fbafd77ee3f65fbcfe07f0bf7dd6ecfa590a50cecc5821cf06e9fc5fff7f1bf98e92fe87f4bfb5fcefea7f63fb9fdeff07f5bfc9fe6ff47f8bfe1fecff7fffbfd5ffa74b7fcbff1fff0007ff400e003004804c00a00b008803c01a01500b806403e01b00e809c05202501576033f56469403ae95e472a1b1680fffdd7101780cc05a03501880e4076041024810c08a03702b814c07a03f02381440abffecff812c0b5d7902c81740ca05f030818c0ce06d03781ac0d207703a81f4102071039821410e07f041823c119d7cd0058fa4eceae5731c786afffeebd67e4115d7f044824c12209504b827c13209b05182a41560ad05882cc1720b505b82bfffdd92cf282ebab20bd05f830c1820c506383341b20d506b83241be0db06e83841ce0ed07283cc25e0eb096761340d64a9413b2960473a1b984cfffe13109d84dc27220910884d441e20d105884c42a21710c886c43e22910e889444613f110fffc45a227118838c46a23b11588bc46e23d11c88fc482245123892448624b12789444b62551268974279d88d025922518ec457e1cd06dbfff129593c4b225713089b44ca26313389a44d627713789fc4e627113a89e44f627d141fffc50e2811428a3c5195a31488a2452629514f8a5c5362a114c8a8c54e29d1578a945522b31558ac455a2bb0a0765341164c9423af15e872c1b27673a93ffeea87553b21d96ec373ebb31d82ecd767bb45da0ed376a3b49dbced57703b8bffeee476fbb65d8aea974c3a0dcdae57720b8adc2adff6f4b74db7ada76c8b5edacad4f8af45722b51608b1c285dc2d075952524ed25851d086f7ffed06772c57e2c91628b0c5962cd1678b545ae2d316f8bb45b22d116e8b6c5c22e91728bc3417ffeed68b9c5e62ef1758bd45ee2f917e8bfc60a2fb1848c0c60e30d1808c4462631718c8c5461631f0c2773b4216509443b015f07301b4771c63bfff18d8c846463271928cac66232f1948cb466633f19c8cd468233d1a18d1c68a348ee6fffc69634f1a68cdc6a63571b18d546a23591ad8d746be36b1b88d846ca3691b98db46ea3771bd8e0c295dd0d09594a514ec257d1cc86d5a19fff8df2cb636f1bc8dfc7023851c58e1c71a38f1c48e5c72239f1ca8e6473a3a51d1fffacc639b1d368547523ad1d08eac75e3b11d98ed47723bd1db8eec78e3c31e58f0478a3cf1e48f347a63d10ae774b42d6589483b216007381b8fffbbaa3d51eb8f647b63df1ee8fa47c23e31f38fb47ca3f12008fcc7de3f51fc8ffc80bfff1fd8fdc7f9d8f201903c822409206901c832415205907c82641d20d90ac84e423212908485242d21990dc2cddd6d0d5972528ed05841d006f3fff21790c486a43b21c90f488e44121f911489644d224914c89e455228915c8b245b22f91afffe46123191c48ba47723391948864171f58efc72636719d8c3c5c62b7145897c46647323491f48f64790c5776344166494d3b516187441be737fffdd4f237755c8da48123a91fc90a483243922c91248d247924492649524c925c939ddb24d927bb624a1fff928c949cdd254929c9564af25692c49664bb25b933c96a4bd25c932497e4cb2669344195d5acc95732408e3c53a1ab05c9dddfff85249a64d726e93549b24f527b93e49b64ff27d93f4ba65d12eb9764bb65dd2ea9787ffdde52f1977c2b25e92f397b4bd65f72f297c4bfa5f32f797d4c025ff3019814c0e6093059844c1a5050b0777b44966094c3b5961c7461bffffc2c615f30b9404c1e61330a986cc3a62f30c987cc4662d3149884c5663131b98ccc6bfff0b2861ca1263931d98f4c8263f3239914c92643325993cc9a65532d997ccae66132c9994cce65d331940c311de0d11599a53cef65971d9873fffeedb9444cd266b33699bcce667133a99e4cee67b3419a04d0a68d3449a1cd3268b3479a43be2695fff9a4cd2e4c33509a8cd3a69f3539a94d366b53569ac5ac26c335c9af4d5e6b335b9aecd8a50b0ad76eb3e562a9313a695a470a1a1fffca4e6bf3609b2cd926c73689b34dca6cf36c9b4cdc26e736f9b6cdba6e93719bacde2507fff9bb4dee6ef3799bd4df26fb37e9bfce0e70b3829c34e066d735599fcca66272fd9c24e1e71138a9484319de2d1559b2538edc58a1d30709a2ffff9c4ce3e50d38b9c64e3a71b3929c84e46727397b58ce5272b6b29ccce62d6f6c7fffca51a1d39a9ce4e6e73d39d9cfce8274b3a19d14e8e74d3a4b645b1a7556cab64dace74f6e09d44ea650f0b577a345966a9513b6962474a1c1fffa57e14528a9d7c13a5173ad9d94ec67613ae9d9ceae76d3b49dbceea7793b59dc4ef7ffe9528284a461512709dccefa7773c09dfcf0678d3c49e1cf1678f3cb9e44f267953cd9e65b7279d3d3949431ddead145a12578ef45961d9073bffeef694bcf4a7a93d59e7cf5e7ad3d09edcf467bb3da9ee4f7a7bf3e19f2cf827c73e277cfffe52b3e69f24fa67d13ed9fbcfae7df3ea9f64fca7e13f39f8cfd27f13e79fccfda7f76df9fe4ff65310c877bb44d65e94b3b3960c73e1bbfffcfd60f13fa9ffd00280d3fea00d01e81340ba065ad2dbd408a055ad6d9b6f2b6edc8a81dfffa06d04282307ba07d04e825414a0b505ed79418a0adae6deb708b67db8eda16bab5c5bce83341c9534361df4d1959ba54cede58b1d3870ffff0c983a4a5a53340294d500e83b41ea10d07e841424a11509684d427a11d0a68674ccfffc1de19529d944ca9e85142aa1950d286b42ca1b53368714cea67d35e9a14d1a69d356d9771ea6950165510cd77db4996889603be16607681d0947fffe519437a72535a8774d4a1cd3629b94e2a6cd38edc94e5a73d3a29cd6e1b675b9655342ba1e53a7fff43d93053b29d54fba75d3b69dd4f8a7e53beda74f9b745b9ada36bbb73dc829fb448947428dd8cce257f2468e6c5521b7062bfff2aaa81512e8994fea7d54029ff505a80dba6a0750eb7b5446a1f6f4b855bf2e17721a257ffea09508a26d44e4c5510a8b5456a25514a8bd466e1351ab8fdc32df76edb6bdb06a31734a9d51265410d978134796749563b916387541c6fffcaba89d528b7bd46ea4952ab7d5bf6e1f712b92dc36df3526b89dc42e4f738ba5dcd7fff465955d47aa4f711a92d4aea5b6eab5f5bfae476d2b9b5cdee4970eb7c5b8ad996b6b8a5d2aa53460958432ddfcd285a2a584efa5991da8747fff52ca97b3828bd531a9754c2a7753da9e5ce6e2b53eb9dd50ae9b760ba75d46ec3763fffd502a87545671d4d287d53faa85506aa7557acadd96e9973ab935c5ae036ebb6a5afee01762aaa51865590b4785346968e9633bf966c76e1d3a177ffe1b70e1946d3ca55b45faa25572a8f551aa9559aab5556aac55aaad357cac9565a0f5fff957c2da539463aaad192ab3560aadd5a2adb56cab3d576a8d533a8ed41e9e34dbb94dca2b2746295e4369e02d1b59ca554ee258d1d48717fff43a74cd102add56fab5d5f687f580ac15662b29597b8bdc0ee796bdb8cdd02e5572dfffd19a8cf55fabfd141d3559aace55c2b5178ead4db56e595abb9f5c6adff6eeb6c5b0aecd764ae0d1a257b0a6786349d6869623bf166876c1d2fffd1e28d746a85bd1baae5571ab9d1a6aeb704b9fdb02e57730bc6dd0ae7b790bd1de32883fffa3642e28df44fa3b5612afd581ad65e3eb7d5aab6b5d12e5d718b815bb2e9f7a2c4a5e92bb148c95f4371dfed1f59da55cee658f1d5871ffff0b9958caca569470acccf66b37776ad85da6eff778bbeddf2ef777abbcdea2eef895fffc2ea58129bba2c9be8eb5adba85d4ef4d453ad75d9eefd768c6c5e9ef797a5bf462631b57a9adfd1c65a90de786b4a56909643c016707701d4fffc29e57f2a2ad0bc2eb5f5b1ae3510ee8d752bac5cbeead755baa5ffaeaf896c6be2abffef038664a96b87273a3a5752b69583bd55e46e877b1bc95ee71ad7abc55df4b15989ac6e5f3ebab4519694375e20d2a5a32594f0259d1dc8756837fffa2950be85b442a36d1de8ab454a3cd1ee8f547ca4751f691f490a3fd28a9054b6fffd28691547ea39516a88d430a0d50127dd3d89e14eb272d3809b54d5267d3289894bf31617acae2522e5ad0df78734b16929663c116787741d65a57ffd9eb5c094f5116b0d481bad5daaf29793bcade5af318c6bcce2baf2f8c2c60e303fff2c1a46b3deed6adfa50575af037d0bdd585af357fcbf2e04b2058eec6cdf9b15b897c61e0a2baf4bd969c341e22d2b5a5a59cf0659f1dd875ffff491959d24a92b5b3adbd252b975caae4d6cab855d9ae2d76ab8f5dbaf6d776bd7600fffd28e573484a4b58b6c31431af65772b995b6aced616ae955eaa454caa39506a78536b209854b0152e25af0e2787b4b969c96a3c3168877c1da96cb4b6973fffacf4b56b415a2acfddbaed976dbb95d66edf8efbb8631320791ac8ce3b3fff2c295ad296bbecc7ac3d806bdd7cebd6df92f71810c135feb20f8f0c6de31715f899c83614abd54ba96c438de26d325a8a5b4f125a51e08777fff4b7abb524eeb75f3adc57be92f771bc15e0ef09786bc2e423231932c8de4c325f92efffd292933604af0d15ec2f630bce5f02fd97fbbeb614f04f91ec8563b71bd8c8c596273263811af852f25b50a978934bd6989683c216807781d89397ffe8ad5debc049d2be379badadeeef5d7b3bdee3d2f7f8f2c78e47720b933ca2e482b152c695b529ebe5fffb0d5e1ef837d3bffdfa7005856c9a64732138f3c6ee31f16389bca46052c5945893ac1f1d5cccc5742410e4053c1ac05d2977fffafa5d72f3b7b0bda5efaf8b7c3be25f0af8d82ebeadf5305782abe8e2030ff857fffd2ab0b15e0c1660570017eabebdf1ef6b79fbc4ddceebb741b98dc6ee0b6efb6cdb0f289884afb52fa5b70bf78a34c169a9693c2968477a1d9fffd26e93b5c895bdecab9b498bcf5ebef917c9bf3e4db26b976cbae5d3295972cb8e5c29812c3fffd2aef95459ae7581affb87ec14e04efdb946c9ce47f21b8f7c70e32f16b89fcbbe156c3749c95dc339de6d0f595a51cec657f1cd86de8e6efdfffcb2658b54aaa4d78abc75f8afad7eac0b603b03d922c8f646b065912c8764278afffe5b92a3a60d8bec33608afcd79eba35bbad2d62eaf3563aa6d4dea4350ba7ad37f2e785ab22d29a5890e077e34616689503b616207481c0fffd8ba90b631bc4526af977d9afbdf6b2477ebbf7e53328f960cafe57b2bb95ccade56ab1ffffa4f5202c39632bec6012fdd888c0b65e30b994ec9c648b2198f6c70632b16989ecb260c2c974ac9644391e00d1c59c2550ee058c1d4071293ffffafecae25bb58cb04d792b13588b3cd8cec3d676b3ad9d2ce7672b38d9c2cdf66efffd2a65752a1b24d8d6c3b60aafdd796b9f5b9ad1d636aef561aa5d4d6a3f509a79d377293881b3bd2fe5bd0d178c34d16a096c3c416907801dcfffc9e1995636a2e605ec6f818bf8e06b29f990c0ce58b29798ccb2e5ef313961cc3e619a632cbb2552a30b3fffb106006fbb885c16e5e72c794dc9be4872178f5c6fe32716789dcc6e06ec6945b93bc19dd5eccb573a40ce3e53b1ab85ce95bfffb09bc5ac4f610b07d87ec1b64eb05d8eaca3621b45da2ac9b64cb43da1ad0b684fffd2becf0edab27d8fac4760eafe579aba15baad2563aaf1562aa654daa4150aa7a537b311882b44530a5c30bc78cb4d56ac9723c716a878c1e2fffd94afe167cbefc34afeb82fb3de0cb31f9bccdde62b3739b8cdbe6db36b9b4cd9e6cacf5fff869d9430b763dba3e00efc3887cc965eb2cd950c9d649321d8f8c71633316d8a0cdee0d6d1b4b1966c39de0ad2159ea564eea5911d68727fff622b125112fc17deb12df72fb79a8cc5e69b34b98ecd1e68b3439a0ccfe67b33b99ca62d9fed1d653c30e07bfff7f3ce0e23732b97ccb4e54f27b927c88e3ef1cb8cfc5ce28f357809b14d11e4c707d74db2dd5a68ef385949c68615ffffbac2127092848c24211f08e846c23211708a844c22210f086842c212107082840c201e3d0e686b42f6155fff83f41a20a503c8134041ff4fe47e73ee1f44f8c7bb3d81e94f34cd26082c7145d93cc251d62ccd574a414e4253d1ac85d70bb67dc32d8a306ffffcbfe17ac739bacf4e7a33cf9e6cf2e7933c79e2cf0e7833bf9deb137ffecfd7f2c1a58f3107808ce0669f32997ecb4654b279926c8863eb1c98cec5c628b3d9860b44d2ba5950e578234816789583ba16407581c8b08d956d03fffc31e18b48b9aac2fe6fb483a40d1fe8fb47ba3cd1de8eb473a38d1be8dbfff612b4059530c9821cf7e02f3879adccbe6072d7955c9fe4a72278fdc73e3471778a5d21621ad194c697042f9e34d365a925b8f145a61e1077a9892e2fffdfdb437889cf6e86303b9eacc8e853427a12d08e84341fa0ed06e833417a0afffcb1f48d4b0c18e0733dd805ce166b332d980cb5655327d928c8963f31cd8d0c5d629342b88ab47d3265cb0d578eb4e56aa9713c696a478a1e1a437ffefe9806cece7633af9d6c03e7533a79d2ce8e74339f9cece6e7333979cace4e72311dfffd24d21f42d822cf8dfdf38b9afccce60f2db957ca0e4af22b8ffc74e34f17b8a7cede032d214b296643a1e0cd2259f2568eec5921d7072b046d3ad03c9db40ba04d01e80bfffa00cffe7fb3fb9fccfde7eb3f39f8cfbe7db3eb9f4fffb477487833d0bc9c73d79d5cdfe6a732797dcb3e547277925c87e3e71c78cdc5be28740388bb48d30e5bf0cf78bb4cd69e96b3c3968c77e1dbfffda4f01b838c3ce02b0ef876c3ae1d30e7872c38e1c30df86ec36e1b30d786ac34e1a3123fffc33d8ff073825c07dfe6fc77cdbdbde86f17775bafdd26e6771db83dbc6db76c5d0ee1eed2f4b3967c3ade0ed2359fa56ceee5931d7872ffff102880c3521d30fe87ec3f21f70fa87cc3e21ef0f687ac3d21e70f2878c3c21df0eefffc3aa1af0c1855c2560ff069829c0f604f0117fdbf95f9efb97d1be35eeef617a5bcd748f88fb4ad31e5c70ff78db4dd6a696f3c5969c7861dfa44fffecd766ab34d9a2c77666b32d992cc7662b30d982cbf65eb2ed972cb765ab2cd962995694b417ffecad640b155852bfd5e8ae956f2b4d590abd5592a9d538a9154329ed4e0d0ce07eccf48394fc2eddaecf3587a4ace8e5631bf866ffff836d19e1eb463a1ad17e8bb45ba2cd15e8ab453a28d13e89b44ba24d11e88b443a20c467fff48983bd0fe8273e79ddce3e6c7337985cb7e56728792dc8be4071d78d5c5fe2a746b87db4952d65a30ed784b49568295d3bc96547621cdd25ffff4bf2ced2ee9734b7a5ad2ce9634afa56d2ae9534a7a52d28e94349fa4ed26e9325cdfffd2568c343da08cf9677338d9b0ccd66132dd958ca164b322d900c75635317d8a8d3061e2d314b496843b1e10d245a02570ef05941d807330a3fffc27e13b09b84cc25e12b093848c23e11b08b844c21e10b083840c1fe0fb07b83cc4961f30cdfffc1d609301d7f8bf15f32f6d7a0bc55dd2ebd748b995c72e0d6f0b6d5b13469850b3652225490c076e33e16289303a615a07081a0d30e9db4ebfffd39e9cb4e3a70d37e9bb4dba6cd35e9ab4d3a68d33e99b4cba64d31e98bfffa5ed2468cb439a06cf8676b3899aeccc660b2d9956ca064ab2298fec74634b1798a6d3a6242d2d4c89724401e38d385aa25c0f185a81e20783fff6aeb56dab2d576aab54daa2d4f6a6b52da92d476a2b50da82d3f69eb4eda72d3769afffda66d0766db2bd906c57615affd7a6ba75bdad3d646af7565aa7d4e6a4750da7bd3874ef893b57d32e5cf10378fb4ed6ae9733c796ac78e1e3
open Friedland.Binary.PivotSteps
def mask := geometric 6776 7018
def z0 : State := (groupRows 6776 58 (row 14 22 22 P) 121 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 6776 mask 15 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 6776 mask 15 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 6776 mask 15 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 6776 mask 15 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 6776 mask 15 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 6776 mask 15 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 6776 mask 15 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 6776 mask 15 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 6776 mask 15 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 6776 mask 15 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 6776 mask 15 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 6776 mask 15 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 6776 mask 15 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 6776 mask 15 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 6776 mask 15 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 6776 mask 15 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 6776 mask 15 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 6776 mask 15 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 6776 mask 15 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 6776 mask 15 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 6776 mask 15 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 6776 mask 15 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 6776 mask 15 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 6776 mask 15 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 6776 mask 15 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 6776 mask 15 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 6776 mask 15 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 6776 mask 15 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 6776 mask 15 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 6776 mask 15 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 6776 mask 15 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 6776 mask 15 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 6776 mask 15 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 6776 mask 15 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 6776 mask 16 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 6776 mask 16 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 6776 mask 16 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 6776 mask 16 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 6776 mask 16 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 6776 mask 16 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 6776 mask 16 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 6776 mask 16 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 6776 mask 16 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 6776 mask 16 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 6776 mask 16 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 6776 mask 16 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 6776 mask 16 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 6776 mask 16 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 6776 mask 16 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 6776 mask 16 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 6776 mask 16 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 6776 mask 16 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 6776 mask 16 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 6776 mask 16 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 6776 mask 16 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 6776 mask 16 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 6776 mask 16 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 6776 mask 16 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 6776 mask 16 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 6776 mask 16 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 6776 mask 16 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 6776 mask 16 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 6776 mask 16 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 6776 mask 16 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 6776 mask 16 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 6776 mask 16 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 6776 mask 16 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 6776 mask 16 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 6776 mask 16 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 6776 mask 16 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 6776 mask 16 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 6776 mask 16 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 6776 mask 16 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 6776 mask 16 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 6776 mask 16 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 6776 mask 16 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 6776 mask 16 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 6776 mask 16 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 6776 mask 16 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 6776 mask 16 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 6776 mask 16 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 6776 mask 16 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 6776 mask 16 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 6776 mask 16 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 6776 mask 17 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 6776 mask 17 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 6776 mask 17 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 6776 mask 17 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 6776 mask 17 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 6776 mask 17 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 6776 mask 17 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 6776 mask 17 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 6776 mask 17 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 6776 mask 17 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 6776 mask 17 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 6776 mask 17 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 6776 mask 17 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 6776 mask 17 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 6776 mask 17 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 6776 mask 17 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 6776 mask 17 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 6776 mask 17 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 6776 mask 17 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 6776 mask 17 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 6776 mask 17 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 6776 mask 17 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 6776 mask 17 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 6776 mask 17 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 6776 mask 17 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 6776 mask 17 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 6776 mask 17 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 6776 mask 17 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 6776 mask 17 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 6776 mask 17 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 6776 mask 17 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 6776 mask 17 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 6776 mask 17 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 6776 mask 17 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 6776 mask 17 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 6776 mask 17 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 6776 mask 17 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 6776 mask 17 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 6776 mask 17 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 6776 mask 17 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 6776 mask 18 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 6776 mask 18 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 6776 mask 18 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 6776 mask 18 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 6776 mask 18 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 6776 mask 18 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 6776 mask 18 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 6776 mask 18 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 6776 mask 18 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 6776 mask 18 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 6776 mask 18 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 6776 mask 18 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 6776 mask 18 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 6776 mask 18 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 6776 mask 18 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 6776 mask 18 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 6776 mask 18 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 6776 mask 18 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 6776 mask 18 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 6776 mask 18 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 6776 mask 18 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 6776 mask 18 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 6776 mask 18 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 6776 mask 18 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 6776 mask 18 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 6776 mask 18 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 6776 mask 18 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 6776 mask 18 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 6776 mask 18 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 6776 mask 18 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 6776 mask 18 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 6776 mask 18 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 6776 mask 18 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 6776 mask 18 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 6776 mask 18 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 6776 mask 18 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 6776 mask 19 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 6776 mask 19 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 6776 mask 19 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 6776 mask 19 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 6776 mask 19 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 6776 mask 19 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 6776 mask 19 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 6776 mask 19 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 6776 mask 19 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 6776 mask 19 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 6776 mask 19 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 6776 mask 19 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 6776 mask 19 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 6776 mask 19 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 6776 mask 19 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 6776 mask 19 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 6776 mask 19 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 6776 mask 19 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 6776 mask 19 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 6776 mask 19 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 6776 mask 19 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 6776 mask 19 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 6776 mask 19 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 6776 mask 19 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 6776 mask 19 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 6776 mask 19 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 6776 mask 19 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 6776 mask 19 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 6776 mask 19 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 6776 mask 19 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 6776 mask 20 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 6776 mask 20 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 6776 mask 20 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 6776 mask 20 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 6776 mask 20 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 6776 mask 20 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 6776 mask 20 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 6776 mask 20 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 6776 mask 20 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 6776 mask 20 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 6776 mask 20 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 6776 mask 20 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 6776 mask 20 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 6776 mask 20 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 6776 mask 20 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 6776 mask 20 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 6776 mask 20 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 6776 mask 20 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 6776 mask 20 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 6776 mask 20 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 6776 mask 20 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 6776 mask 20 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 6776 mask 20 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 6776 mask 20 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 6776 mask 20 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 6776 mask 20 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 6776 mask 21 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 6776 mask 21 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 6776 mask 21 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 6776 mask 21 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 6776 mask 21 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 6776 mask 21 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 6776 mask 21 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 6776 mask 21 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 6776 mask 21 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 6776 mask 21 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 6776 mask 21 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 6776 mask 21 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 6776 mask 21 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 6776 mask 21 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 6776 mask 21 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 6776 mask 21 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 6776 mask 21 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 6776 mask 21 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 6776 mask 21 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 6776 mask 21 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 6776 mask 21 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 6776 mask 21 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 6776 mask 22 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 6776 mask 22 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 6776 mask 22 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 6776 mask 22 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 6776 mask 22 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 6776 mask 22 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 6776 mask 22 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 6776 mask 22 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 6776 mask 22 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 6776 mask 22 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 6776 mask 22 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 6776 mask 22 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 6776 mask 22 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 6776 mask 22 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 6776 mask 22 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 6776 mask 22 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 6776 mask 22 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 6776 mask 22 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 6776 mask 22 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 6776 mask 22 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 6776 mask 23 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 6776 mask 23 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 6776 mask 23 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 6776 mask 23 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 6776 mask 23 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 6776 mask 23 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 6776 mask 23 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 6776 mask 23 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 6776 mask 23 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 6776 mask 23 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 6776 mask 23 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 6776 mask 23 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 6776 mask 23 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 6776 mask 23 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 6776 mask 23 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 6776 mask 23 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 6776 mask 23 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 6776 mask 23 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 6776 mask 24 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 6776 mask 24 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 6776 mask 24 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 6776 mask 24 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 6776 mask 24 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 6776 mask 24 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 6776 mask 24 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 6776 mask 24 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 6776 mask 24 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 6776 mask 24 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 6776 mask 24 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 6776 mask 24 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 6776 mask 24 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 6776 mask 24 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 6776 mask 25 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 6776 mask 25 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 6776 mask 25 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 6776 mask 25 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 6776 mask 25 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 6776 mask 25 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 6776 mask 25 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 6776 mask 25 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 6776 mask 25 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 6776 mask 25 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 6776 mask 25 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 6776 mask 25 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 6776 mask 25 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 6776 mask 25 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 6776 mask 26 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 6776 mask 26 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 6776 mask 26 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 6776 mask 26 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 6776 mask 26 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 6776 mask 26 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 6776 mask 26 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 6776 mask 26 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 6776 mask 26 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 6776 mask 26 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 6776 mask 26 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 6776 mask 26 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 6776 mask 27 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 6776 mask 27 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 6776 mask 27 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 6776 mask 27 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 6776 mask 27 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 6776 mask 27 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 6776 mask 27 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 6776 mask 27 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 6776 mask 27 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 6776 mask 27 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 6776 mask 28 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 6776 mask 28 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 6776 mask 28 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 6776 mask 28 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 6776 mask 28 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 6776 mask 28 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 6776 mask 28 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 6776 mask 28 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 6776 mask 28 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 6776 mask 28 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 6776 mask 29 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 6776 mask 29 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 6776 mask 29 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 6776 mask 29 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 6776 mask 29 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 6776 mask 29 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 6776 mask 29 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 6776 mask 29 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 6776 mask 30 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 6776 mask 30 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 6776 mask 30 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 6776 mask 30 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 6776 mask 30 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 6776 mask 30 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 6776 mask 30 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 6776 mask 30 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 6776 mask 31 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 6776 mask 31 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 6776 mask 31 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 6776 mask 31 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 6776 mask 31 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 6776 mask 31 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 6776 mask 31 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 6776 mask 31 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 6776 mask 32 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 6776 mask 32 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 6776 mask 32 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 6776 mask 32 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 6776 mask 32 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 6776 mask 32 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 6776 mask 33 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 6776 mask 33 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 6776 mask 33 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 6776 mask 33 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 6776 mask 33 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 6776 mask 33 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 6776 mask 34 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 6776 mask 34 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 6776 mask 34 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 6776 mask 34 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 6776 mask 34 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 6776 mask 34 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 6776 mask 35 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 6776 mask 35 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 6776 mask 35 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 6776 mask 35 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 6776 mask 36 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 6776 mask 36 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 6776 mask 36 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 6776 mask 36 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 6776 mask 37 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 6776 mask 37 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 6776 mask 37 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 6776 mask 37 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 6776 mask 38 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 6776 mask 38 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 6776 mask 38 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 6776 mask 38 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 6776 mask 39 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 6776 mask 39 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 6776 mask 39 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 6776 mask 39 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 6776 mask 40 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 6776 mask 40 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 6776 mask 40 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 6776 mask 40 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 6776 mask 41 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 6776 mask 41 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 6776 mask 42 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 6776 mask 42 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 6776 mask 42 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 6776 mask 42 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 6776 mask 43 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 6776 mask 43 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 6776 mask 44 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 6776 mask 44 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 6776 mask 45 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 6776 mask 45 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 6776 mask 45 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 6776 mask 45 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 6776 mask 46 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 6776 mask 46 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 6776 mask 47 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 6776 mask 47 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 6776 mask 48 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 6776 mask 48 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 6776 mask 49 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 6776 mask 49 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 6776 mask 51 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 6776 mask 51 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 6776 mask 52 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 6776 mask 52 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 6776 mask 53 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 6776 mask 53 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 6776 mask 55 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 6776 mask 55 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 6776 mask 56 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 6776 mask 56 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 6776 mask 58 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 6776 mask 58 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 6776 mask 60 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 6776 mask 60 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 6776 mask 62 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 6776 mask 62 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 6776 mask 64 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 6776 mask 64 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 6776 mask 67 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 6776 mask 67 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 6776 mask 70 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 6776 mask 70 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 6776 mask 73 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 6776 mask 73 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 6776 mask 77 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 6776 mask 77 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 6776 mask 81 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 6776 mask 81 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 6776 mask 87 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 6776 mask 87 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 6776 mask 93 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 6776 mask 93 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 6776 mask 101 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 6776 mask 101 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 6776 mask 112 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 6776 mask 112 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 6776 mask 127 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 6776 mask 127 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 6776 mask 149 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 6776 mask 149 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 6776 mask 188 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 6776 mask 188 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 6776 mask 280 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 6776 mask 280 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 6776 mask 106 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 6776 mask 106 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 6776 mask 1 z235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 14 22 22 121 P 7018 ops=true :=
  PivotSteps.verify_of_pass 14 22 22 121 P 7018 ops (by decide) (by decide)
    (PivotSteps.append 6776 mask 15 7003 z0 z1 step0 (PivotSteps.append 6776 mask 15 6988 z1 z2 step1 (PivotSteps.append 6776 mask 15 6973 z2 z3 step2 (PivotSteps.append 6776 mask 15 6958 z3 z4 step3 (PivotSteps.append 6776 mask 15 6943 z4 z5 step4 (PivotSteps.append 6776 mask 15 6928 z5 z6 step5 (PivotSteps.append 6776 mask 15 6913 z6 z7 step6 (PivotSteps.append 6776 mask 15 6898 z7 z8 step7 (PivotSteps.append 6776 mask 15 6883 z8 z9 step8 (PivotSteps.append 6776 mask 15 6868 z9 z10 step9 (PivotSteps.append 6776 mask 15 6853 z10 z11 step10 (PivotSteps.append 6776 mask 15 6838 z11 z12 step11 (PivotSteps.append 6776 mask 15 6823 z12 z13 step12 (PivotSteps.append 6776 mask 15 6808 z13 z14 step13 (PivotSteps.append 6776 mask 15 6793 z14 z15 step14 (PivotSteps.append 6776 mask 15 6778 z15 z16 step15 (PivotSteps.append 6776 mask 15 6763 z16 z17 step16 (PivotSteps.append 6776 mask 16 6747 z17 z18 step17 (PivotSteps.append 6776 mask 16 6731 z18 z19 step18 (PivotSteps.append 6776 mask 16 6715 z19 z20 step19 (PivotSteps.append 6776 mask 16 6699 z20 z21 step20 (PivotSteps.append 6776 mask 16 6683 z21 z22 step21 (PivotSteps.append 6776 mask 16 6667 z22 z23 step22 (PivotSteps.append 6776 mask 16 6651 z23 z24 step23 (PivotSteps.append 6776 mask 16 6635 z24 z25 step24 (PivotSteps.append 6776 mask 16 6619 z25 z26 step25 (PivotSteps.append 6776 mask 16 6603 z26 z27 step26 (PivotSteps.append 6776 mask 16 6587 z27 z28 step27 (PivotSteps.append 6776 mask 16 6571 z28 z29 step28 (PivotSteps.append 6776 mask 16 6555 z29 z30 step29 (PivotSteps.append 6776 mask 16 6539 z30 z31 step30 (PivotSteps.append 6776 mask 16 6523 z31 z32 step31 (PivotSteps.append 6776 mask 16 6507 z32 z33 step32 (PivotSteps.append 6776 mask 16 6491 z33 z34 step33 (PivotSteps.append 6776 mask 16 6475 z34 z35 step34 (PivotSteps.append 6776 mask 16 6459 z35 z36 step35 (PivotSteps.append 6776 mask 16 6443 z36 z37 step36 (PivotSteps.append 6776 mask 16 6427 z37 z38 step37 (PivotSteps.append 6776 mask 16 6411 z38 z39 step38 (PivotSteps.append 6776 mask 16 6395 z39 z40 step39 (PivotSteps.append 6776 mask 16 6379 z40 z41 step40 (PivotSteps.append 6776 mask 16 6363 z41 z42 step41 (PivotSteps.append 6776 mask 17 6346 z42 z43 step42 (PivotSteps.append 6776 mask 17 6329 z43 z44 step43 (PivotSteps.append 6776 mask 17 6312 z44 z45 step44 (PivotSteps.append 6776 mask 17 6295 z45 z46 step45 (PivotSteps.append 6776 mask 17 6278 z46 z47 step46 (PivotSteps.append 6776 mask 17 6261 z47 z48 step47 (PivotSteps.append 6776 mask 17 6244 z48 z49 step48 (PivotSteps.append 6776 mask 17 6227 z49 z50 step49 (PivotSteps.append 6776 mask 17 6210 z50 z51 step50 (PivotSteps.append 6776 mask 17 6193 z51 z52 step51 (PivotSteps.append 6776 mask 17 6176 z52 z53 step52 (PivotSteps.append 6776 mask 17 6159 z53 z54 step53 (PivotSteps.append 6776 mask 17 6142 z54 z55 step54 (PivotSteps.append 6776 mask 17 6125 z55 z56 step55 (PivotSteps.append 6776 mask 17 6108 z56 z57 step56 (PivotSteps.append 6776 mask 17 6091 z57 z58 step57 (PivotSteps.append 6776 mask 17 6074 z58 z59 step58 (PivotSteps.append 6776 mask 17 6057 z59 z60 step59 (PivotSteps.append 6776 mask 17 6040 z60 z61 step60 (PivotSteps.append 6776 mask 17 6023 z61 z62 step61 (PivotSteps.append 6776 mask 18 6005 z62 z63 step62 (PivotSteps.append 6776 mask 18 5987 z63 z64 step63 (PivotSteps.append 6776 mask 18 5969 z64 z65 step64 (PivotSteps.append 6776 mask 18 5951 z65 z66 step65 (PivotSteps.append 6776 mask 18 5933 z66 z67 step66 (PivotSteps.append 6776 mask 18 5915 z67 z68 step67 (PivotSteps.append 6776 mask 18 5897 z68 z69 step68 (PivotSteps.append 6776 mask 18 5879 z69 z70 step69 (PivotSteps.append 6776 mask 18 5861 z70 z71 step70 (PivotSteps.append 6776 mask 18 5843 z71 z72 step71 (PivotSteps.append 6776 mask 18 5825 z72 z73 step72 (PivotSteps.append 6776 mask 18 5807 z73 z74 step73 (PivotSteps.append 6776 mask 18 5789 z74 z75 step74 (PivotSteps.append 6776 mask 18 5771 z75 z76 step75 (PivotSteps.append 6776 mask 18 5753 z76 z77 step76 (PivotSteps.append 6776 mask 18 5735 z77 z78 step77 (PivotSteps.append 6776 mask 18 5717 z78 z79 step78 (PivotSteps.append 6776 mask 18 5699 z79 z80 step79 (PivotSteps.append 6776 mask 19 5680 z80 z81 step80 (PivotSteps.append 6776 mask 19 5661 z81 z82 step81 (PivotSteps.append 6776 mask 19 5642 z82 z83 step82 (PivotSteps.append 6776 mask 19 5623 z83 z84 step83 (PivotSteps.append 6776 mask 19 5604 z84 z85 step84 (PivotSteps.append 6776 mask 19 5585 z85 z86 step85 (PivotSteps.append 6776 mask 19 5566 z86 z87 step86 (PivotSteps.append 6776 mask 19 5547 z87 z88 step87 (PivotSteps.append 6776 mask 19 5528 z88 z89 step88 (PivotSteps.append 6776 mask 19 5509 z89 z90 step89 (PivotSteps.append 6776 mask 19 5490 z90 z91 step90 (PivotSteps.append 6776 mask 19 5471 z91 z92 step91 (PivotSteps.append 6776 mask 19 5452 z92 z93 step92 (PivotSteps.append 6776 mask 19 5433 z93 z94 step93 (PivotSteps.append 6776 mask 19 5414 z94 z95 step94 (PivotSteps.append 6776 mask 20 5394 z95 z96 step95 (PivotSteps.append 6776 mask 20 5374 z96 z97 step96 (PivotSteps.append 6776 mask 20 5354 z97 z98 step97 (PivotSteps.append 6776 mask 20 5334 z98 z99 step98 (PivotSteps.append 6776 mask 20 5314 z99 z100 step99 (PivotSteps.append 6776 mask 20 5294 z100 z101 step100 (PivotSteps.append 6776 mask 20 5274 z101 z102 step101 (PivotSteps.append 6776 mask 20 5254 z102 z103 step102 (PivotSteps.append 6776 mask 20 5234 z103 z104 step103 (PivotSteps.append 6776 mask 20 5214 z104 z105 step104 (PivotSteps.append 6776 mask 20 5194 z105 z106 step105 (PivotSteps.append 6776 mask 20 5174 z106 z107 step106 (PivotSteps.append 6776 mask 20 5154 z107 z108 step107 (PivotSteps.append 6776 mask 21 5133 z108 z109 step108 (PivotSteps.append 6776 mask 21 5112 z109 z110 step109 (PivotSteps.append 6776 mask 21 5091 z110 z111 step110 (PivotSteps.append 6776 mask 21 5070 z111 z112 step111 (PivotSteps.append 6776 mask 21 5049 z112 z113 step112 (PivotSteps.append 6776 mask 21 5028 z113 z114 step113 (PivotSteps.append 6776 mask 21 5007 z114 z115 step114 (PivotSteps.append 6776 mask 21 4986 z115 z116 step115 (PivotSteps.append 6776 mask 21 4965 z116 z117 step116 (PivotSteps.append 6776 mask 21 4944 z117 z118 step117 (PivotSteps.append 6776 mask 21 4923 z118 z119 step118 (PivotSteps.append 6776 mask 22 4901 z119 z120 step119 (PivotSteps.append 6776 mask 22 4879 z120 z121 step120 (PivotSteps.append 6776 mask 22 4857 z121 z122 step121 (PivotSteps.append 6776 mask 22 4835 z122 z123 step122 (PivotSteps.append 6776 mask 22 4813 z123 z124 step123 (PivotSteps.append 6776 mask 22 4791 z124 z125 step124 (PivotSteps.append 6776 mask 22 4769 z125 z126 step125 (PivotSteps.append 6776 mask 22 4747 z126 z127 step126 (PivotSteps.append 6776 mask 22 4725 z127 z128 step127 (PivotSteps.append 6776 mask 22 4703 z128 z129 step128 (PivotSteps.append 6776 mask 23 4680 z129 z130 step129 (PivotSteps.append 6776 mask 23 4657 z130 z131 step130 (PivotSteps.append 6776 mask 23 4634 z131 z132 step131 (PivotSteps.append 6776 mask 23 4611 z132 z133 step132 (PivotSteps.append 6776 mask 23 4588 z133 z134 step133 (PivotSteps.append 6776 mask 23 4565 z134 z135 step134 (PivotSteps.append 6776 mask 23 4542 z135 z136 step135 (PivotSteps.append 6776 mask 23 4519 z136 z137 step136 (PivotSteps.append 6776 mask 23 4496 z137 z138 step137 (PivotSteps.append 6776 mask 24 4472 z138 z139 step138 (PivotSteps.append 6776 mask 24 4448 z139 z140 step139 (PivotSteps.append 6776 mask 24 4424 z140 z141 step140 (PivotSteps.append 6776 mask 24 4400 z141 z142 step141 (PivotSteps.append 6776 mask 24 4376 z142 z143 step142 (PivotSteps.append 6776 mask 24 4352 z143 z144 step143 (PivotSteps.append 6776 mask 24 4328 z144 z145 step144 (PivotSteps.append 6776 mask 25 4303 z145 z146 step145 (PivotSteps.append 6776 mask 25 4278 z146 z147 step146 (PivotSteps.append 6776 mask 25 4253 z147 z148 step147 (PivotSteps.append 6776 mask 25 4228 z148 z149 step148 (PivotSteps.append 6776 mask 25 4203 z149 z150 step149 (PivotSteps.append 6776 mask 25 4178 z150 z151 step150 (PivotSteps.append 6776 mask 25 4153 z151 z152 step151 (PivotSteps.append 6776 mask 26 4127 z152 z153 step152 (PivotSteps.append 6776 mask 26 4101 z153 z154 step153 (PivotSteps.append 6776 mask 26 4075 z154 z155 step154 (PivotSteps.append 6776 mask 26 4049 z155 z156 step155 (PivotSteps.append 6776 mask 26 4023 z156 z157 step156 (PivotSteps.append 6776 mask 26 3997 z157 z158 step157 (PivotSteps.append 6776 mask 27 3970 z158 z159 step158 (PivotSteps.append 6776 mask 27 3943 z159 z160 step159 (PivotSteps.append 6776 mask 27 3916 z160 z161 step160 (PivotSteps.append 6776 mask 27 3889 z161 z162 step161 (PivotSteps.append 6776 mask 27 3862 z162 z163 step162 (PivotSteps.append 6776 mask 28 3834 z163 z164 step163 (PivotSteps.append 6776 mask 28 3806 z164 z165 step164 (PivotSteps.append 6776 mask 28 3778 z165 z166 step165 (PivotSteps.append 6776 mask 28 3750 z166 z167 step166 (PivotSteps.append 6776 mask 28 3722 z167 z168 step167 (PivotSteps.append 6776 mask 29 3693 z168 z169 step168 (PivotSteps.append 6776 mask 29 3664 z169 z170 step169 (PivotSteps.append 6776 mask 29 3635 z170 z171 step170 (PivotSteps.append 6776 mask 29 3606 z171 z172 step171 (PivotSteps.append 6776 mask 30 3576 z172 z173 step172 (PivotSteps.append 6776 mask 30 3546 z173 z174 step173 (PivotSteps.append 6776 mask 30 3516 z174 z175 step174 (PivotSteps.append 6776 mask 30 3486 z175 z176 step175 (PivotSteps.append 6776 mask 31 3455 z176 z177 step176 (PivotSteps.append 6776 mask 31 3424 z177 z178 step177 (PivotSteps.append 6776 mask 31 3393 z178 z179 step178 (PivotSteps.append 6776 mask 31 3362 z179 z180 step179 (PivotSteps.append 6776 mask 32 3330 z180 z181 step180 (PivotSteps.append 6776 mask 32 3298 z181 z182 step181 (PivotSteps.append 6776 mask 32 3266 z182 z183 step182 (PivotSteps.append 6776 mask 33 3233 z183 z184 step183 (PivotSteps.append 6776 mask 33 3200 z184 z185 step184 (PivotSteps.append 6776 mask 33 3167 z185 z186 step185 (PivotSteps.append 6776 mask 34 3133 z186 z187 step186 (PivotSteps.append 6776 mask 34 3099 z187 z188 step187 (PivotSteps.append 6776 mask 34 3065 z188 z189 step188 (PivotSteps.append 6776 mask 35 3030 z189 z190 step189 (PivotSteps.append 6776 mask 35 2995 z190 z191 step190 (PivotSteps.append 6776 mask 36 2959 z191 z192 step191 (PivotSteps.append 6776 mask 36 2923 z192 z193 step192 (PivotSteps.append 6776 mask 37 2886 z193 z194 step193 (PivotSteps.append 6776 mask 37 2849 z194 z195 step194 (PivotSteps.append 6776 mask 38 2811 z195 z196 step195 (PivotSteps.append 6776 mask 38 2773 z196 z197 step196 (PivotSteps.append 6776 mask 39 2734 z197 z198 step197 (PivotSteps.append 6776 mask 39 2695 z198 z199 step198 (PivotSteps.append 6776 mask 40 2655 z199 z200 step199 (PivotSteps.append 6776 mask 40 2615 z200 z201 step200 (PivotSteps.append 6776 mask 41 2574 z201 z202 step201 (PivotSteps.append 6776 mask 42 2532 z202 z203 step202 (PivotSteps.append 6776 mask 42 2490 z203 z204 step203 (PivotSteps.append 6776 mask 43 2447 z204 z205 step204 (PivotSteps.append 6776 mask 44 2403 z205 z206 step205 (PivotSteps.append 6776 mask 45 2358 z206 z207 step206 (PivotSteps.append 6776 mask 45 2313 z207 z208 step207 (PivotSteps.append 6776 mask 46 2267 z208 z209 step208 (PivotSteps.append 6776 mask 47 2220 z209 z210 step209 (PivotSteps.append 6776 mask 48 2172 z210 z211 step210 (PivotSteps.append 6776 mask 49 2123 z211 z212 step211 (PivotSteps.append 6776 mask 51 2072 z212 z213 step212 (PivotSteps.append 6776 mask 52 2020 z213 z214 step213 (PivotSteps.append 6776 mask 53 1967 z214 z215 step214 (PivotSteps.append 6776 mask 55 1912 z215 z216 step215 (PivotSteps.append 6776 mask 56 1856 z216 z217 step216 (PivotSteps.append 6776 mask 58 1798 z217 z218 step217 (PivotSteps.append 6776 mask 60 1738 z218 z219 step218 (PivotSteps.append 6776 mask 62 1676 z219 z220 step219 (PivotSteps.append 6776 mask 64 1612 z220 z221 step220 (PivotSteps.append 6776 mask 67 1545 z221 z222 step221 (PivotSteps.append 6776 mask 70 1475 z222 z223 step222 (PivotSteps.append 6776 mask 73 1402 z223 z224 step223 (PivotSteps.append 6776 mask 77 1325 z224 z225 step224 (PivotSteps.append 6776 mask 81 1244 z225 z226 step225 (PivotSteps.append 6776 mask 87 1157 z226 z227 step226 (PivotSteps.append 6776 mask 93 1064 z227 z228 step227 (PivotSteps.append 6776 mask 101 963 z228 z229 step228 (PivotSteps.append 6776 mask 112 851 z229 z230 step229 (PivotSteps.append 6776 mask 127 724 z230 z231 step230 (PivotSteps.append 6776 mask 149 575 z231 z232 step231 (PivotSteps.append 6776 mask 188 387 z232 z233 step232 (PivotSteps.append 6776 mask 280 107 z233 z234 step233 (PivotSteps.append 6776 mask 106 1 z234 z235 step234 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex6776

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7406 : BoundedSquare 14 23 :=
  LiftTwo.bounded 14 23 Ex7406.P 7664 Ex7406.ops (by decide) (by decide) Ex7406.check

theorem witness6776 : BoundedSquare 14 22 :=
  LiftTwo.bounded 14 22 Ex6776.P 7018 Ex6776.ops (by decide) (by decide) Ex6776.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H1_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness7406
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness6776
