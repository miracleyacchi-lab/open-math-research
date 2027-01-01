import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1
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
namespace Friedland.Binary.Ex8112
def P : Array Point := #[(3459,25853375,50865459),(3647,28224082,2716861),(1061,64791252,34311066),(1991,27174670,61621663),(3211,55690486,20354973),(3965,31983881,24028287),(2390,59838334,60942425),(895,33868962,9346501),(1155,9378181,50721162),(389,41498041,53646999),(1027,66253844,61052038),(2182,65953617,47323309),(3319,40392965,60543333),(602,20813652,6627896),(2990,4948771,60320017),(3484,45901385,22159161),(1934,37568461,6757944),(1450,29136779,21219602),(2503,42978087,61271135),(838,64867856,37079237),(1954,29708649,58069967),(2136,17481344,4179513),(3298,61637136,36822587),(3752,942323,6259369),(2948,56377568,26764595),(2910,55354410,52683664),(2737,41960880,76694),(2507,33123450,55570386),(3554,22356321,16368582),(2992,21824096,47220652),(3566,4226804,12822296),(3757,38085002,14878297),(978,53911574,64930528),(584,53900462,36439440),(1835,6121400,5398628),(4069,21478501,58726114),(2081,66972743,62601419),(2005,7318749,20229752),(2258,19534765,47416534),(512,36738138,22330509),(3337,61891132,36257820),(833,64682110,53648646),(2471,36723991,39434314),(1179,29862709,6149326),(2443,53548513,25830279),(1299,38631286,16247537),(1190,12339222,12709837),(3365,12531207,2212742),(2510,65853911,44067666),(1066,31979454,4636233),(368,45548394,50841939),(534,58839064,10036153),(3783,2593192,56536549),(329,60275378,46930759),(3781,55657466,36279047),(2800,26259434,56228184),(2889,35203562,18497493),(2138,54467481,15804254),(3480,14441915,60065049),(2784,39580888,55382483),(3891,28147018,38902674),(1128,30236779,33061544),(2705,43029991,66857732),(2869,61534884,65931801),(3250,23982531,5527958),(1329,41123179,7740991),(1993,39397917,42288473),(1374,56712197,12776109),(996,1087770,49089411),(1111,7860750,47334105),(904,24968537,53323561),(699,22316124,28597177),(3342,4173666,6751657),(3208,9821952,57399730),(2858,14681646,3035607),(3347,38511498,42560872),(3728,62848775,35849419),(2467,45673564,4965848),(110,8351277,42614123),(773,40690683,55706138),(2360,8032628,26253620),(375,24839671,55958353),(4017,7787725,2442229),(2481,1452002,13058778),(3937,65142032,12413257),(2942,8314464,32160827),(863,48798562,53737195),(251,62878936,45590219),(94,36523021,28562797),(2542,6811565,56096478),(1065,4697910,14819602),(295,43414451,20203898),(1435,29264072,12100930),(251,33798474,31348647),(162,40029426,6772710),(2865,66319339,26258102),(817,17457248,24062239),(3705,49096732,31555673),(3434,60552612,61638288),(2334,11369893,46821658),(2756,13650929,64863999),(3144,3895733,52925291),(2770,10617202,56735485),(664,22972206,35532414),(1027,7866021,40049993),(3775,29683193,44668051),(717,886090,31650246),(2791,27508286,60404558),(2332,58707150,34131577),(3759,20900788,43549190),(1463,26081340,56214490),(2694,16839807,10295357),(2297,46360331,834588),(1876,49766215,5306553),(1376,49594533,3066640),(2230,18849751,9048799),(984,51148139,63963428),(1974,23637458,40945511),(1180,45191342,24105585),(2418,63545775,59857318),(2596,57295829,41679762),(543,48024402,20823719),(1590,50230038,27811121),(3396,43676655,5417237),(7,39901383,12905675),(2862,22441318,10742773),(981,14971842,42775150),(1836,25410642,47670780),(3586,45216289,38127997),(3583,27810343,2116982),(1648,58498005,47098989)]
def ops : ℕ := 0x5ffffffffffffffff000001c006004000801400c009004002c01400c006803c0220120070043ffe014009805402e01600c806803001c00e806c03c01f010008804c021011809004a02701500a405002c01680ac06002e01780d006c03101900e406a03301b80e007803afff80ec07e03d02080f80800420218118088047022812009204b025013409804e027814c0a5fff02801440aa05402c81580b605702c01700bc06002f81840b406202e81900ca068033018c0ce06903501bc0da06e03581c00e207303901d00ee075fff81b00fe07603d81f00f207a03e81e00fc0810400220104085041821010e08a043023011208b046823bffe08f049825012009504b026c12409104c026412e09a04e027414409e04f82841400a3052029814a0a9054029c1540ab05602b415e0b105702c01640b3fff82d016a0b605b82e01720bd05d82e81780be06102fc1820c506183101800c606383201940c9065833019ffff067034019a0d306b83441b00d406a83581a40d906f836c1b80da06e83781c20e6070038c1c40e4072839c1d00e907503b01d60ed07703bc1e00f1fff83c81e80f607983dc1ea0f807c83fc1f80fa07d83f41fc102082040020c1050818404210109085041c21610cfff8434220111087043c22611208a845023211608b846823011b08e847023c12308f849824012509084a0248127094848825612c09684c826212a09704bfffe13b09a04cc26013609a84e426e1380a004f027a14309d04f828214409f852028a1460a48508297fff0a5051c29814e0a785342a41510a985402a81550b085582b21580ad855c2b415c0ae858c2bc1640af85802c41660b485942ce1680b605b42d416f0b705cbffe16b0b885c02ea1730ba05d82ee1790bf05e02f617a0be05f43001810c105fc3061840c2861fffe1880c4861831418b0c6864031c18f0c886303241930ca865c3301940cc865833619c0ce866833c1a00d0868c34419f0d2069834e1a50d606b43521aa0d586b8351fff0d806bc3641b30da06c43701b60da86e83781b90db86f83761bd0df87003821c30e10717ffe1c60e387203921c40e587303941ce0e6873c3a61d40e807443a41d60eb87703b01d50ec87683b61dd0ef87803bc1e20f187983c81e10f487943d81e70f47ffc3d41ed0f787ac3e41ee0f807c43e61fa0fb07dc3e81f50fc07ec3fc1fc0fc87f44001ff100880fffe202103881441220a104083441620e108883c418214109885442021210b086043421c10b887443621e10c888844022411288a044c22711188a445c22a1527ffc54c22b15508b054a2a71540abc5522ad1580ab05562ae1588ac85662b515b0ad056e2b915d0ae3ffe2bb15e0af85802bd1608afc5842c31620b1858e2c51640b245982ca1658b3859a2d01688b5059e2d31690b685ae2d616c8b6c5b02d516e8b785b822dfff8b805be2e31708b885c82e51738b985d42e91768bb05d02eb1778bc05dc2f41790bcc5ee2f517c0bfbffe2f117b0be46022ff17d0bf46002fb17e0c0c6043071820c146123061840c2c61830a1880c3461c30f1888c4862831318a8c5c63231818b0c74634231fff8c6c63e31c1900c8464631e1920c8864a3271950ca065a3301930ca465632f1960cb86623321998cdbffe33519b8cd067033a19d8ce467c33f19e8cf06803421a20d046863451a38d186943491a40d2c69834f1a68d386a03511a90d506a63571ab0d606aa22f1b07ffc6b235a1ae8d6c6c235c1af8d8c6c435e1b28d9c6d23661b20da06d636a1b68db86de3721b88db3ffe3701b98dd46ec3741bd0de46f037d1bd8e006ee37e1bf8e0c70437c1c08e187083851c40e2870e38d1c48e2c71c38c1c80e3c7223921ca0e58726232fff8e5472e3981ce0e6473639a1cf8e7473c3a01d08e8874c3a31d28ea075a3a41d60e9c75c3a91d88ec075ffff1d50ec87563b41d98ed476e3b81db0ee47763bf1dd0ef47863c21de0ef87883c61e38f207803cc1e48f2c7823c51e50f3c79c3cd1e88f407a4233fff8f507ac3d31ec0f547ae3d91ed8f687b83de1ee8f807be3e31f20f947c23e21f38fa47d03e61f50fafffe3ec1f80fb87de3ed1fa0fc87e23f51f98fd87ee3f91fc0fec7fa3fc1fd0ffc7fc4022001010802403204101480c407204902c81440f2081030822234207104bffe40d20a904c82841620b906c83241820e107c83a41e20d1080842422214908c84a424214109885bfff215909c85443221610bc85c43721810c486643821a10d886a43921f10e887843d21f910487644022191108844472231124890445226112c894237227113c89a450fff91448a645522911588b045422b91688b245c22d91788be46122e91888c0463232119fffe46923291988d046c23511b48e046e23a91bc8e246b23a11c88e647623b91e08f247a23d91f090247f23f12008fa482242120c90e4852431220912230245122c925fff246123491e494248123892649124b925492c49b24c126893849924f127c9404a22519277ffe4a1252929094e4ab25492b494c4b025612d495c4af25892cc9684b225b92e096c4b925d92e897a4be26092f09884bf26013189924c82671308998235263932c9944cd2a4952bffe54b2a41530a9a54f2a81548a9c5512aa9560aa65542ab1564aae55a2ae9573ffe55b2af9578ac05612b11598ac65682b29590ace56a2b915a4ada56b2b795b8ae056c2b995d4ae25762ba15f4af45782bf95ecaf25802c395f09a42392c195fbffe5822bb9604b085882c31624b165852c61634b2c58f2c51638b205912c9164cb2a5982ca165cb35fff2cc9670b3c59b2ce9684b3e5a32d01688b4a5a72d21698b505ab2d516a4b5a5af2d616ccb605b12d716c8b685b62da96dcb745b82dd96f499e23afff96e4b7c5bf2e01708b885bc2e19714b825ca2e3171cb905c92e7972cb9a5d02e61754ba45ce2eb174cba9fff2e89760bb25d72ed1774bb85db2ef177cbc25e32f01790bd25e22f29798bce5ea2f697b8bd65ec2f797a0be25f22fa17dcbf65f32fa97c09a823cfff97d89a25fa2fc17e4bf85fd2ff980cbfc6003009810c0e6053011824c0c60b3041834c1460f30a18309a7fff3071844c2a6133091840c3261830d1858c3861b30e987cc2e6203111878c426263119890c4a62731418a4c5462b31798b0c5a62e31818c49ac240fff98c89a063331a18d8c6a63831c98dcc7663a31f18f0c7a63f3201904c866423239910c8a646324992bffe64826b9934c9864b327193cca065232a195ccaa65332c1944cb265632d9968cb865d32f1984cc065f3311990cce6633331994cd066933599b09aa23dfff99a8cda67033719bcce267333b19d4ce467733c99e0ce867c33d99e8cfa67f33f1a08d006813419a1cd09fff3429a24d1068a3431a2cd1a6913461a38d2668f3481a48d2869534b9a64d2c69834d1a78d3669d34e1a80d3e6a13511a8cd4a6a63521a9c9b623e3557ffcd506a93559ab4d586ae3581ac4d5e6b335a9ac8d686b835b1af0d6e6ba35d9b00d726be35e9afcd826c23629b0cd886c6fff9b1cd926ca3661b20d966cf3681b34d9c6d236a9b4cda86d136b1b60db26d736e1b6cdb46dd36f9b80dbc6e43711b84954206fff9b8cdca6e83751ba4dcc6eb3739bb0dda6ef3771bc0de66f13791bdcdea6f437b1be0df26fa37d9bf0dfffff37e9c04dfc7023821c00e0a7083871c0ce127063839c28e1e70c3881c2ce2471338a9c34e2271638b9c60e3271a38d9c70e2871d3909c809c0241ffffffce3c72238f9c94e467283939ca4e547263921cb4e5672e3961cbce6073139b1cc8e6673939b9cefffe73839d7ffce7873d39f1cfce807413a19d08e887493a31d14e947473a41d2ce9c7503a89d4ceae7553a79d48ea87563ac9d60eb475b3ae1d789c223ffff9d74ec07613b21d7cec47633b31da0eca76a3b59db0ede76e3b69dc0ee27723b99de4ee87763ba9fb8ef9fff3bb9fbcfd87f33f89fc0fda7f23fa1fd4fec7f73ff1fe4ff47f83fd9ff0ffa8003ffa005004803402201900a809403a02101480b4071dec9b0244fffa03d01881040a203502681240aa05d02281640ca06d04282040d2079038818411209903e823412209503a827fffa0a505082a415a0b906082c416a0c905e831419a0d106e83641c20d507283c41d20ed07a83f41f2109080841422a1110868464239de89b2242fffa129092848425a13109a851427213d0a485042b214d0a885542ba1650b685a42e21610ba85e430a1810be862432218fffe868432a1990e286743521a50da86c435a1bd0dc87343821d10ec87743c21c90f287543d21ed0fa87e43e22050fe8804411df89b4236fffa211106886442a21d112888446223911488b446a24512688f449224112e89444aa26112c89a44ca26d13a89cfffa27d14289e45022891508a4451a29514e8a6454a2a91568ae45622bd1608b1456a2c91708b4459a2d916a8b945d22dd1768bc45e9de09c4243fffa2f917e8c0460a3091888c5461a31d1908ca46323251988cd465a33d1a48ce46c23411a28d346a23591aa8d9fffa3711b48d746f236d1ba8df470a38d1c08e2472a3a51cc8e4473a3ad1da8e847623c11de8ee47523dd1e88f147923d91e68f547c9df49c6245fffa3e11fe8fe47d23f51f88fb480a409200903482241920a907484a42121490b486243921e90d4882457ffe911489a45122491748c245923491948da47123c91f48ea481242923492248924a927494249925892949524b925a92f49824c92569344999dfc9ba256498fffd26e93649c24d527893b49ca4e927c93d4a025052849464a224fd2869454a3a52129294a4a5a533ffe94d4a7254d29e9554a8a5512ac9574a825712b09524ada5692b295d4b0a58d2c095e4afa5952c89624b425992d296a4b3a5ad2de96e4b81e1c9c82574b6fffd2d89714b925cd2ea9744bc25d92ee97a4bca5f12f697e4c025fd2fa9814c1260d30a9884c3a619317fff4c2262531898e4c7a62931a9914c9a6413249944cb26553329974cd267933099b4ce269534099d4d0a67d3449a34d526913569a74d31e109ce2473c0fffd3509a94d626b535e9ae4d826d13649b14daa6d93669b74dc26e93789b94dda6f537e9be4e0270bffe9c14e19e213889c54e427193929c74e6a7293969cf4e827453989ce4eaa74d3b29d84e927513ac9d74eda7693ba9dc4efa7793c29e04f11e149cc2494f2278d3cbfff4f3279d3d09ea4f4a7ad3dc9f24f627b53ec9f14faa7e93de9f34fa27dd3f09fb4fca807ffe9fd4ff27f13fea065002809408a055062821406a07505282541ca0f5092845420a1350aa85d428a1650c286543ea1c50d2879444a1b50e9e249ca248ffffffd44ca23510a88144aa285152a41452a92548aa5152aa9354caa59530a9a54daa7153ea9d54baa8bffffff54f2a81542aa8551aa9154aaa65552ab1552aab5572abd55aaa75582acd562ab255aaadd570ab455caae9580abb55f2af556cabf5169e289d224b55e2b0bffeac15622b1958aac3563ab21594ac9565ab315a0ad2566ab3959ead156b2b555a6ad856a2b5d5b3fff56e2b695b6add56f2b815c8adf5712b855c6ae6573ab955d2aea5742bb15d6af0577abb55e4aee578abd15e6af657aabe55eeafa5161e189d024657dfffd5f0afd57e2c015fcb01581abfd60ab045832c0960eb095842c31614b0b586ac3961eb10588ac4fffeb1258a2c5562cb1758c2c65634b1c58eac7963eb20592ac91636b235932c85644b28593aca9652b2f5962cad65cb30596acc5668b325159e2c9d4259517accfffe4eb59b2ce5674b3759aacf5670b3b59f2d01678b3f5a3ad0968cb435a2ad11690b415a4ad294604ed5a5fffd698b4f5a6ad496a0b535a72d456aab545ab2d616aeb595adad756b4b5c5af2d8d6c0b5f5b0ad896cab685b32d916ceb6c5171e309dc24afffada56d4b715b6adb96deb6b5b9adc16e4b745baadd96f2b7a5bbaded6f0b7d5be2e016fcb815c1ae096feb845c37ffd712b875c2ae21714b8b5c6ae39722b8f5c62e41734b925caae4d728b965cbae65730b9d5cdae7173cb9f5d0ae8974eba051a1e389d824c5d1fffd74aba85d22e99752bab5d52ec175abac5d7aeb9762bb45d92ed5770bb95dd2ed976ebb35de2ef7ffebbe5ddaf0177ebc15e1af0978abc65e3af21788bc95e52f2d798bce5e6af3d7a0bd45e9af457aebd55e92f597b0bd95edaf757b8bda51b9e3c9e025afffaf897bcbe05efaf917cabe15f32f8d7d0be75f52fa57d6bec5f72fb57e0bf25f8afbd7e6bf45faafdbffebf75fc2fe9804bf95fdaffd802bfd5fe300d808bfe602b001812c0a603302180ec0d605b04981cc0c608b03d820c1360b3061828c155199e349f625cfffb05d834c1b60cb081838c2260eb07984ac1f613309d842c2361230a1852c2a61630ad85cc32618b0bfffec2d61830cd868c3561b30e186ec3a61eb0ed87cc39620b0f187ec436213101888c45623311d890c49625b135894c4c627b14189cc515191e489f82586297ffd8a6c5562a31598b0c5a62cb16d8aec5c62f317d8bac6063131858c6c64633b1998d2c6563431a98d6c6c6377ffd8e2c6f636b1c98e0c7363b31d18eac7763c31e58fac7a63fb1f18f6c8063f3205906c846433215904c87645b221912c8a51b1e509de24e646b233ffec92648b23d926c8e6483259930c9564cb26992ec9b64e327593cc9f650b289946ca4652b283ffeca6654329d956ca965832a9964cac65a32cd96ecb665db2e996acb865cb2f197acbf66032f9988cc2661b4d9a6ad3869a34dda72cc65229e4c9f425b656b4f7ffecae69d3501a7cd4169fb4f1a86d3b6a2b509a88d466a3b521a98d496a5b535a94d4e6a7b54598ed54662b541aa5fff6aab54daacd576ac356dab2d5d6ad3571ac0d5e6b13585ac6d5f6b2b599ad8d646b4359dad4d6b6b6b5a5adecaf5059d9c98621f6b735c1ae4d76fffb5c5aead736bbb5e1ae8d7a6beb5e5af8d7b6bfb5f9b00d816c13611b06d886c3b625b0ad8c6c37ffdb1cd8a6c9362db1ad8f6c83645b26d946cab66db3ad966cbb669b30d9c6d03689b32d9f6d2b685b4cda36cf36a5b4ecc951c9e449e224dfffb691b587956d5b6a1b5edb16d536c9b5adae6d836cdb6adb46dbb6d9b70db96dd36f5b78dbb6dfb6f8f21fff6e03709b82dc46e1b715b8edc86e6b719b94dc96e7372db98dcf6e83745ba4dd36eab75dba8dd96ec3759bb6ddc6ed3779bc0cc15189e7c9fa25d6effffdbbade16f33795bc6de26f3b791bd2de86f5b7b5bdedea6f837c5bdcdf66f637cdbeadf46f937ddbf0df96fdfffdbf4dfc6feb7f9c06dff7003805c04e077023821c0ce0a702b825c1ae0c707382dc26e0f7083859c22e1270ab85dc28ccd51a9e609e4250fffb861c36e1970d3889c3ee1c711b899c3ce2770eb881c48e28714b8a9c4ae2c71738bdc42e2b716b8c3ffee33718b8d5c6ee3271a38edc78e3671c38e5c7ce3a7213911c7ae3f721b901c8ce45723b921c82e4b724b929c9ce51726393dc9accf51d1e849e825efffb941ca4e5672a395dca6e5572c3971cb2e5a72db975cc6e5e7303985cbee627323999cd0e65735b99dcd2e6a736fffdcdee6c73739c1ce2e7473939d5cf2e7373e39ddcf4e7673c39edcfce7d74039fdd02e827433a11d06e88742ba25d0ecd051d9e589e624f3d03a29d1bfff7463a41d24e8b7473a3dd22e9374aba59d30e9474bba69d3ae9c74cba81d42e9e74dba7fffeea23cbba8dd4aea4753ba99d50ea9755bab5d58eae758baa9d64eaf759bac1d68eb775abae1d6ceba75dbae5d7aebc75f3afdd86ccc5211e789fe260fffbb05d80ec27623b41d8cec7762bb21d96ec97673b29d9aecf7693b51da6ed176b3b31daeed576c3b67ffeedb76e3b69dbaedf7703b79dc2ee2772bb8ddc8ee6774bb9ddd0eea775bbb1ddcef1776bbbdde0ef67793be5de6ef477c3bf1deacce5221e889fc268fffbbdd9a2cd277dbbe9dfeefe77ebc0de00f04780bc09e10f057833c31e1af077873c25e14f0f785bc4bffecd47883c45994f1378a3c55e2cf1b78c3c65e38f17790bc69e3cf207913c75e46f24792bc99e54f28793bcade58f2d794bcbde5ccd551c1e90a00261669bccde62f30fffbcd1e6cf3779abcc9e76f3a79cbcf5e78f3e79fbd05e88f407a1bd09e92f457a33d1d9aef4bfffbd21e94f4d7a73d3dea0f527a9bd5deb2f567ac3d69eb8f5d7adbd7dec0f5e7b93d89ec2f637b23dc1ecef717b9bdd1ecccd65231e94a02262fff9409eeaf767edbf71fb2f787efbf61fbafda7ef3f81fc6fe57f13fa5fccfe47f3bfa1fc2fea7f73faca08f79fffbfb1fe0fed7f7bfc5fe6ff57f93fd1fecffa7fc3fddff2ffb7fe3ff5ffcfff800c00a001003802c01a00f00b8064025eeece65241e8ca0c2643c1402a009fff7b4403601d010804403e02301280a405602f01680cc06203701a809c07204501d812407cf6101e7bd4083fff026810c09604702781440a605502b816c0b205f02e81840ca06703181ac0d206d03781c40e607503e821c0edecacc85121e009b823881e7ffe07f040822411e085041822c0f6091049825412e09904d828411a09d04f828c1620a5056829c1520abfff82bc1660b505b82f41860c105d82fc18a0b906383241a20d5065833419e0d706983641b60e106f83741ca0e307683bc1d1ef6cd95239e9ca0625ffffc1ce0f107583cc1f60f507e83e41fe10108283dc21a103083842422a10f0858474232113088845c242127fff84ac23e123094846c24a12f09684c426a13309f84e426e13d09d851c2821430a685242961450a7854c2a215b0aa85842b1efacd85219e98a0e263fffbdf21570af859c2ba1650b185f42d216f0bf85b42d61710b985d42f21770bd86043061890c2863430e18af7e863fffe1950cb864432619b0ce868434619f0d2866434e1ab0d486bc35a1b30d886dc3721bb0da86f437e1c10e3870c389f00cda51e1e649ea251fffbd461cd0e5873c3a21d30e487543ae1db0ec87743be1e10f187943d61e70f487bc3e21f90f687cc3fdf030fa87ec3fa207fff88043ee205104882c42620f101884442e215106887444621910f88b445221b110889445622711788d4465ea8cb15069da498a22188c4473fff11d88dc47a24311f890448e245125892449e24d12889544a625712c89744b625f130899c4c7fff13489ac4da26513a89bc4e627113c8a0c4ee27f13d89f45022871468a3c50a2891488a2c52629514b8a6453629d14f8a8c541f04cdc5249ea4a12265fffa92a2a91528a9b36e2ad15a8aac5662b71578aec5722b115e8b0c57e2c91608b545962c71668b6458bffea4b8b3b3762d31688b945b62df16e8b5c5c22e71718ba45da2eb1778bdc5e22f317a8be45fa2fb1818bfc6123011888c1460df06ce85261ea0a0a2668c3c615ed3fff8c3462631518b8c8c63231b18f8c8464a3291938c7465633519c8cbc65a33119e8ccc677fff19f8cdc685ed51a08d1c68a34b1a78d346923591ad8d446be3631aa8d5c6ba3611b78d946ce36b1b88db46e63691ba8ddc6f9efecde5269ea8a102678debe12385fff8dfc6f23811c38e2c70638d1c78e5c7363991ce8e4473e3a11c98e947463951d38ea4755f17fff8eb47623b31d78edc76a3cb1e08eec7863c51e38f2479e3d11e98f547ae3d91ed8f7c7ba3e11f193f4a023e527d94447d9f18cec5271eaca14269fffc79a3e727c93fca0a509281941ca2e50b2869464a2650f28a9474a3652128f9494a4e52329494b4a63fff1f58fbca5652f29994d4a6e53929d94fca8654529e9504a9254b2a39534a9e5532a89554ac25592ab956caba5632b2957c7e1f1ace75279eb0a1826afffcace3f32b495ac7d25752b695bbd325712bb95ccaf257f2bd9614afa5832c39604b1e5892c6964cb17fff1fa9014b2a59af559644b2e59f2d09674b325a52d396a4b565ad2d796ccb465b12db96d4b765bf2de96e4b825c52e797247edf14ce95299ebca2426e8fefffe5c3200972c8065c72e69744ba65dd2ea9764bbe5ed2f2975cbb65e12f1979cbd65e92f897bcbe640bfff97d4bee3f92fc97ec7125ff3009814bfa6033039824c1e60b309985cc1a619308986cc3a61530f989cc4a62131498ac811f1eced52a1eb4a1a273fffc7fa62331698bcc6a63732498f4c6663b31898fcc72641322990cc9e64b326995cca2647329996ccaa659fff998c80e66532f9974cd2661335999ccda66f33899d4ce667733c99ecd0668133e9a14d0e68d34599fcd1268f3489a4c81df26cdf5281ee4a1c271fffcd2a69734d9a733ae6a534c9a8c81a69f3509a9cd526ad3589aacd666af35f9aecd8e6b735a9b04d87ffecea8ffcd7a6b93659b24d9a6cf3689b14daa6d93699b6cdbe6d736e9b8cdc26e53739ba4dd66f33769bbcde26f737c9bd482df1ccef52a9ec4a16277fff9ec99e11a99044e066fb37e9bfce027093829c1ce1670d3889c54e3271338b9c3ce3e71b3909c74e44f5ccf1fffc8267293939c94e5a41539a9cc4e5672f3999cece8273739e9ce4e7e7433a29d24e967473a79d34ea67573aa9d64831f22cee52b1ed0a2026c90a4ea3fff3ad28dceba75f3b09d94ece7693b59d8cef27753b69dbcee677d3b89e04eee77b3bf9e1cf07ffe51590acf0a7893c59e34f227993c99e74f1e7973cd9e54f3e7a53d09e9cf467a93d69ebcf567b33d89ed4f767b93db9efc839f20cf252e1ee0a2827067a7ffe7c13de9f0cf8a7c93e59f44f8e7cf3e99f54f9a7d73ed9f64fbe7dd3f09facfc67e53f39fa4fdbffecf39fbcfe67f53f89fdcff28013ff9fed0067fd403a02d00a81f408a03d02680d404a05d02a81b40ca075042825414a09c861f28cf55289ee8a2c272fffd04682b419a0bd05a831421a0d485a83741ea0fd08e83b41ca10508a851424a16509684f429a1350ae433fffa1550b685d430a1ad0be863432a1bd0ce869439a1d50f286d43ea1ed10a87143ba1fd102883443a23511288b449a244869f24cf652d1ed8a2e275fff946642f21ba25511e89744ca26d13a89f450a28d14a8a9455a29d15a8b1457a2cd1768b945aa2dd17bfff21ca3051849bd4638ef51aa8bf46ba3151928d9465a36d1a28dd467a37d1d28e1471a3951de8eb473a3c51e68ed484a3e4875f2acf85291eeca30274fffbe5a8f547da3f520690548ba41d21a90b488a43d23291f489a46d22a91d491a48524a92749fa4a527bffef98a4ad25a9414a1a90548ea43524a915496a4f526a9454a6a5752aa9654b6a5d52fa98d4caa61533a9b54e2a69537a514879f32cf952e9ef4a38278fffd4f242320da51d4fea7753aa9f54f6a81541aa15512a87546aa2d51ea91549aa6554aa9554eaa8d52e43f4a5aa6d543fff5568efd552aaf55aaaad56eab155daaf5566ab955fab05586ac5563ab45592acb566ab3d5aead956ea54483ded6ccb5139e0c9be23b91033fbfff222ab555beae1572ab8d5d2ae7575abc55daaef579abdd5f6af557eabfd5f2b05581ac35613ffecfa913560245d585ac45626b1758dac55632b2358eac7d64ab29595acb564eb2f590acc566ab3959eacdd682b3f599a53c89df2ed025301ef0a3a279fffd68ab475a4a525696b4d5a7ad456a6b575aaad7d6b2b5b5b0ad8d6d6b5d5b2ada56dab675b8adcd6fbfff5bfa54d6eab795c0ae156f6b895c1ae1d716b8d5c8ae3d732b935caae5d73ab6f59dac1d5a6a9f535ae6d73ef8b5d1a5c48bdf34d0052f9ef8a3427652f3e6e957fffa5551eeba15d2ae9d752bb15d7aecd75abb55dbaefd776bb95e1aef578ebcd5e2af057914c5fffa5cd7a1f39499a56579ebcb5e9af5d7b6bd55ecaf857c6be75eeaf957d2beb5f8afbd7dabf35fbafd57f2bfb5fea5748c5f48cf75321efca3c27afff9f014b1230affc842c054a6b005812c03603b04582ac0b607b06583ac1b60bb07d81ac23612b085857ffe7c2530c8d64654bab0a584ec31619b0b585ec3561bb0e5876c3d61fb14d882c55621b115896c4d624b13d8aec5162ea5dc8cdf4ed0553b1f04a5c28a7cf52f297b4befffd306c6162db1658bec63632b1ad8d2c6d633b1c58e6c6f63ab1dd8fac7f640b20d909f3b4c2fffd2fe95f4c3b1e5916c87648b22593ac8d64cb25d91ec95649b27d936ca1652b28d94ecab656b2cd96acb7658a6348d1f3ecfb52b9ecca1e26b7b652b7ffefa0a585976ca965cb2f5986cc165fb31d992cc5665b3459a6ccd66ab33d9b2cd766db3759d2980fa2fffd9bdedb4b2b3859cecef678b3e59d6ce5679b3b59f6cfd67fb3dda02cf5681b415a16d07684b445a1ed1b686a63c8ddf42cfd52c9ed4a2226db44d327fff68ab495a4ed1d68cb47da42d23697b4a5a56d2d698b4e5a66d3769db4d5a7ad416a2b4fda87fff4d4b51daa6d556a7b525abed516abb535ab6d616acb59dac6d5d6b2b5a5ad6d6d6b7b60daead816b8b61dae6d776c2a69c8e9f4cd0153b9f4ca5e28b7d2fffe471236b625b16d79498b64db1ad916cab65db1ed9b6ccb675b3eda16d3b68db4ada96d5b6f69a3ffefa89204896dad4c5b6bdb6adb16dbb6e5b76dbf6e1b705b8edc96e5b715b9adcf6ebb745ba6dd96eab7bdbd2f896f0a6b48e5f52d1c53c1f48a6028c681d35e9abfffb76dbbaded6f5b7cdbf2df16fab7fdbeedfb6feb81dc02e03704b815c16e1770ed34dc429a5fff67e5c1a9637c7b87dc46f937c8be5df2af8d7cdbe75f32f9f7d0d355f46fab7d2bef6a0afa7a71befdf92fc1714a6cc8f1f62d065329f14a4227dfffc8f6487715b89dc4ae2f4c4bf0dc5afa97e2bf1df9afcb7e7bf4e11f4d77e8bf7e9b34dfa84d41ea73fff23b91f5362e35718bf5dc66fdb7ecbf75fe6ff17eab8ddffaff77f1bfe5ffeffb7fac006007005804c03e00f00b71ca6dc909f7ed1a53c9f54a6228dfff9cd1e3f469b83dc22faf70ac03602f011812c0a604f02b809c0b6063037817c0f606703981ac0ee083ffefaba6fe07ee89821b8e9cd7045823b94e0bb059830c16e0bf063833c1960d306b836c12602afe17d6c1c6a7707b71ea6d4925f5ad085331f0ca3e27bfffd3769b94dea795bc6ddf825c1e5bcb06f839c1d60fb07f846c24612707784ac25e13709984fd42e9b7fff4e1a71532ee51497b8fdc870a184ec28e1530a5853c2c615b0ab859c2be18350f861c31618f515a6ed45ea7b0cd72ba72492df80d1b5349f50a6628f9227ffee5924eb96dcbb0c986ac32e1b30cf86dc3461a70e186ec35e1c70df87ac3961cf0fd87cc3ee207fff251b9861ee425886ba1e20b0ff880ba2e217107884c43e23311188ac45e1d70b7841c13e036fe77d9d386a2311b742a72c989f7cd1d53d1f58a6428efffd3b6e55897a59dd37113746c4a492b131896c4ae27b13389ac4e627f513a86c4dea8353fab6d51f4324c9fffb97dd2296b4ecc50dd1f1458b1c4ee28f1498a5c53e2bf165a8fd6869d7167aa1d5c7507549ab7e86eae7193749a784931f54d045341f10a4027c6707ffe427221a5a623f15d8b7c5862e31758b4d5169d316b8b9d52eafb57babbd75eaeb587ad3d68ebaa490d07c5b7ffe49b8bbc5352db1798a0c60e2f717d8c8c5fe3031998cac65e33719d8d0d606a9b519a72c67ebb71a374aa68488df0ace15201e709f0254fffd26ae678d6931dcc71a5739c69e2a71a98d7c6ae3671b58d8c98e38b5a5aecd6aec1b5afb07d82ec13fff24fb9b5d331c949bc71dd2f1b78e9c72e39b1cf8e8c7563bb4e7a8dd866a9f5ddad4d5e6aa757fac1d77ec2b1d775ca79c995f84d1f53d9f60a68290fffd382e9f776ba863b31e18f1c77e3b71fd8f3c7a63cb1fb900d476bcb551b09d8f743fa4daf4e93f4a6ea3fffa735d571ff901b906377209903c83e9db1f9902c82e42b211aaad486c235e1af3d627503a55d11ea1ec8b20d74ea77c941f58d095319f18a4427ea64642e995fffa666437231916c8be477219af1d7bebdb5ebb0bd86ec3b61fb10d906ce36abb21d8fed4aa0d4f1c84ffff23791cc8d519b233a91d55e47b5f3a77d616c4f6a7b3ad91ec5b5f9ad8d646abb529a7aebaed5323f75da66c891f0cce251f1e689ec252fffdaf6e44d1ec88dd7f243923c99e483249935c98648b269932c9b64e3277937ca7e4eb29b93fca5e52bffed0abaf64f329994ebb065432ff952b5f64f724b90ec7b63731858a8c4761d30b5840c136032fe57d8ea2ed5b2a3778a83c9a1f82d2053e9f5ca6a291fffd39e9e9723c61e3df221926caae4a327393eca0654f2a9957cac65672ad965cad65732db95dcb2659bfff4eea74659f2b7969ba9e6072fd968caf651324f90fc7d638318d8acc4961e30bd844c156042fed7dceba6d6b2d9779a84499df86d2353e1f64a6e293cb7dd5fffe7dba8565c72d596bcb865bb301972cc16b6b58bad6d6ceb6f5b9adde95f71ba89adeee1f70bfff4f6c7add87307ae13a6e4a7309974cc369e7311985dac6db7aefaadd49ec4b5f7d78d63f51ba59d10ee2ecf3331754a85c9a9f8ad2253f1f68a6c29291548b3fff70c51ee5ceeb1914d925d9b2bf987d7c6c975bfb27d94ec9b657d12eaff57babbb28eadf56a4cca67929fffeeefae0b9add9f317ac6ccce9e3525989dacedb3bedaacee4ec475f5d7ad96751fa5bd13eb0ecab335763a6748a1f0ece351f9e6c9ee253fffb42df654f8ca0eb8b65f942ca1dd4b6b7945d8aecf7291b30d9dece7af7daeed6f6b3b57b57ed4f6a1f8ffffbbd3393319509ccee63f34199bd9f6d7f6b9b5ddb8edbbb8fb86ee26eeb741d76eae750ba51d0eed56f5333977da7dc949f5cd0e5359f1ca4627f920c957fff725c95e4aae6592eda05cdf65bb2eda0ed0b67fb43da2ed1bb5fd60efdf7ebbf3df8efbf8aa4d3fff922dd8aec9b60b9a66cb367b6fce66e8f77bb89debefbbbfbbf1ee476c3817d7ceb17523a5dd14f1771cf3a177ea7ac959f66d0d5351f20a48280fffdced4d998ab84ed276894e3cc6e58b6bd98edba6dcf6efb61db87793bc7de2ebcf783bbfddeeeef7714fffffa865d9733d780cda67376e5a01dd0ef5770fbeff15f027bf9c23ee676cb777d7eeb2752ba61d16ef0f1c73cf791a7d4951f5ed0f5369f24a4a281bbdde0eeff9a1cc8ed8b695990dc67fff6f19a4dbb6e2371be00dc5f7fbc97e30f16f923c8fe46f22f913fff790ccfdda7345738cd366d7779b47dc56e8b811bf0f17ef5bc05de8ee776d3845d80eb37533a65d18f24f09334b781a86c9b9f8cd265411f78a74296fffd272a1d9bccdc6d937219badd3673b723ba5dd47873749de6dd3f72bc2fe16f0af853c27e12f08f843fff9a7cf3533f36f49ddbae7477bbb8fdd4ef0f7efe2cf18f097bffde5ee5f6c7815d7deb1f527a5fd15f0cf1c339f795a88c9b5f88d215409f74a722957e57fff3a5b8ecdb6eaf7839e8de0675377dbbfde278cb78be1af26f863ccbe4cf31f98bcc3e4af2ff97bfff9abcf4be233739d3da46e537b5baae076fd378de4ff19f86fc03de7ee6f6cf8edd7feb2f52fa63d17f3370a3407793a8849adf90d245401f70a70294cdf5c9b381fffa3fe6ef37f9bdd8a6de7725b93dcbf8d3c6be4ef327943cffe67f3ef9f3cf7e7af3cf9e32ed4f9cd4de533abbd8fffe7af401bf2de47033cd1e52f1b787bc09deaee876db8e9d82eb4753ba69d1af40709b383724a404771e70c944f81d30950204fffb44247f756cc9675aed1b7cdbd6e5772dd9cde1766bb33d98ecbf65bb2bd94ec9f64bb23d90ec7f63bffed0c9235daaf05b98cd1e7ab7b7bf5e07f9fbcc1e51f1bf877c07de9ee7f6d78e5d81eb3f537a67d19ecdf0a7405792a87c9b1f98d255421f80a78298a7e5db375dbc7fffed8f6f777cdbf664f823e6bf40fa1bd07e9cf4dfa6bd33e98f4bfa5bd2be94f49fa4aa25fffdecde1f40973ade56eb77e7c0de13fa0bcd5e53f1c787fc0bdebee8f6dfb3bd83eb4f53fa6bd1bf4ef1d73d9797a7bc95df6ed115379f2ca4e283fffe6aa452fb4ced670b38bbb2dbeeec375fbfcdfdeeb37f3bf8e22efdb887c42e20f10387fc3ee1ef0f1f93fffce248af2efc79cf6e817859c12dfd6f7b793bb1dcd6e036cdb4cd996c635fdae4d656ac352da7cf43f11b3b1799a804961f60d135381f30a50284fffe5e1f6b785cbce75f3519accbae7733b79dfcece7873dd9f0cf7e823443a06d0fe87b43ba1cd0de86bffefb8bc3681f3f19dece366c732d97dcb1e52725f915c7de38718f8adc49e1e70bf845c15e046fef7ddf36704f441796a89c9bdf96d275419f7ca76297fffde13829c10cf06ff782d4fde0bf057c73ed4f42fa13da3ea1f67fb3bd9beccf65fb2bd93ec8f63fb1bfff4ffdee5e63413bcce0c70ab7fdc44f4ffa23cdde54f1d7883c0ddecee976e3b3dd84eb57543a6dd1cf6af1e3445788a8a49c5f9ad285429f84a7a299b9f7ffeeb379cce1eed3397bcedeff0af85bc2ee31f18b8c3c60e2ff17b8bbc5ce2df16b8b3c58e2bf15ae79fffbc56792eb5c7acfa712385fc1ae006f8379fbb5dcdee076cfb4dd99ec675ffae5d65eac752fa7df68719b44779ba7f4969f6cd125371f28a4c28293867d73cbfffdf0efa33e3be6df2ef937c7be2dfff1f3807caee56f2b3957caae54f2a394fca6e52f293fff259d0668933bbc77e32f127861c1ce016fab7a1bb6dce6e0b6d1b4ed9a6c6b601ae6d666acb531a7ef6972c33e576da8b49c9f9cd2a5431f88a7c29a694fffef1b76ecbe671f83dbcbdf4fa7bdadea0f76fbb3cd3eeaf74fba3dcfee6f72fb93dc7ee2f70fb83ffed14ba05e6b3edc4ee41682bdb1c68f527a2bce1e56f1e788bc11deeeea76ebb41d86eb6754ba71d1ef77f2db44d78ca8c49d1fa0d2c5441f90a8029cfffe82f895c4bd07f14388febee18fa8bd77ebaf5cfae3d6feb6f5afad3d67eb2f58fac3d5feaef56fab344bc1de197fff3e7c4ce35fbafdafc7bf51fa27cdfe55f1df887c0fdedee9f6e7b3fd85eb5f547a6fd1df5e72bf41b76fa68c8b5f12ce55209e749f2255ccbe6c2f3bfffcd6e7fb3f3a2cd15e8ab453a28d13e90347fa3ed1ee8f3477a3ad1ce8e346fa36d1ae8d2ee5fffd17684b3f99e2ce466bb32997acb0651b259912c7c637b1898aac4861db0b9842c14603afe97daf7970d348d7a2a81496df74d165391f38a54286fffc97ae7b9cad0871378a5f0cf78fbc3e13eeef83fc1be0bf04f81fc0be03f00f7ffbfbdfbefcf7dfbebfff25cbcfe7eb483cb1e3ffbcfda7ebff52fa2fcdbe57f1ef88fc13defeeaf6efb43d87eb6f54fa73d1ff85f14742373fa8ac9ddfa6d2f5459f9ca8629ffffddc38c9c7de1b71abdb3f26f847c93e47f22f90fc83e3ff1ef8efc73e37f1af8cfc63e2ff16f8afc53fffc04e1c5daf8d9cb3f857bd3db5ec0f537a33ce3e58f1f7893c15df0eeb76f3b45d88eb77553a75d20f9472034877a0a8e49e1fa8d305461fa0a882a0fffbdba96fc86e42f2133efc9ce0cf26b933c98e4bf25b92bc94e49f24b923c90e47f23b91bc8ce45f22bfffa0ea74f2d1edfc81e33f13f867c1be00ef9f79bbb3dccedff6cbb4bd98ec5f5fbae3d64eabf52ba7bf5ef26f48979ea8bc9cdf9ed2b5439f8ca7e29bfffde3aee77c0bc4de86f477bcbdddeeaf737b8bdbdedaf6b7b4bd9decaf637b0bd7debaf5b7acbd5deabfff7a4bc5ddd6eb7741b93dc36de76d9b5fda96d17671b2bd8f6c47609af7d756b775a1ac3d5b6aa7539f39727b4277bda8cc9d5fa2d2d5449f94a8229dfffd3ab45bcd4e1bf34b86bcd0e67f33b99bccce65f32b993cc8e63f31b98bcc4e61f30b983cc0e5ff2faa37a42ffff2cb941c7ee36f14f873c1fe02efaf7a3bb7dceee0f6d3b4fd9aec6f603ae7d66eacf533a7ff86f34f46778fa75c91df46cff52d9edca2626fd0ae853fffa30d17e8cb48fa60d2fe97b4bba5cd2de96b4b3a58d2be95b4aba54d29e94b4a3a50d27e93bfffa45d18e85f3fb9e3ce4e6bf32b97bcb0e51f25b913c7ce37f18b8abc48e1df0bb843c14e03efeb7dbf92f2d74c57bea8d49d9fa4d2e5451f98a8429effff287971cbae5cfc3beebf74fb9fdcbee3f70fb7fdbbedbf6cfb5fdabed3f68fb3fd9becbf64fb1fd8bfffc83e68f1a793bf27f88fbdfdbbec3f54fa3fcebe5bf20f89fc1bdf3eecf6ffb4bd8beb8f55fa7bd23fbcf2df4c37c1a8ec9e5faad315469fa4a8a2a1d0cffffebfa16bb8fd73eb7f5afacfd63eaff56faafd53ea7f52fa8fd43e9ff4efa6fd33e97f4afa4fd234c9ffffbc5dd3431f2af887bdbdb9ec2f547a3bce9e5af20789bc19df2eec76fbb49d8aeb8755ba79d22faf72ef4957a6a824981f78d1853a1f40a58288bdffffff5bfacd31fddbf53fa8fd3fe9bf4bfa4fd1fe8bf43fa0fcffe7bf3bf9cfcdfe6bf33f98fcbfe5bfff7a8fbd7d83491f2cf897be3dbdec4f557a43cede5cf2178a3c1ddf4eed7703b4dd8ceb97563a7dd24fd573574cb7c2a8f49e9facd325471fa8a8c2a2fffe93390fceee4ff3b39d7ceae74f3a39cfce6e72f3939c7ce2e70f3839bfcdee6ef3739b7cdae6cf3634cdfffe6b72f3945c88e377153875c20e036fb37a5bb8dcf6e136d5b50d9b6c73605ae8d676ad3535a80f95f3bf4977a7a81c97df76d175399f3ca56287ffff42ba13d08e83f41ba0bd04e81f40ba03d00e7ff3fb9fbcfce7df3eb9f3cf8e7bf3db9ebcf4e79f3cbfffcf0e6bf2f7947c89e37f157877c21e03efb77a7bb9dcfee176d7b51d9bec77607ae9d67ead7537a81fd7742f4cf7c3a8fc9edfaed335479faca8e2a3cfffd1be8bf44ffffd0be83f40f9ffcfbe7bf3cf9dfcebe73f38f9bfcdbe6bf34f99fccbe63f30f97fcbbf57ffffbbfd773f7f29f87fbd7db7ec1f53fa37ce7e59f1ff897c17df1eebf6f7b47d89eb7f557a77d21fa1f3b74937a5a80c975f72d155389f34a52285ffffe53f27f92fc8fe43f1ff8efc6fe33f17f8afc4fe23f0ff86fc2fe13f07f82fc0fe03efff7efbefdf3f5fffffbdfd87e8ff2df89fbe7dbfec5f55fa47cefe5df21f8a7c1fdf5eedf707b4fd8deb9f567a7fd25fcaf3c749b7a9a82c985f7ad1953a9f44a5a289
open Friedland.Binary.PivotSteps
def mask := geometric 8112 8384
def z0 : State := (groupRows 8112 64 (row 12 26 26 P) 131 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 8112 mask 11 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 8112 mask 11 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 8112 mask 11 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 8112 mask 11 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 8112 mask 11 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 8112 mask 11 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 8112 mask 11 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 8112 mask 11 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 8112 mask 11 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 8112 mask 11 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 8112 mask 11 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 8112 mask 11 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 8112 mask 11 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 8112 mask 11 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 8112 mask 11 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 8112 mask 11 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 8112 mask 11 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 8112 mask 11 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 8112 mask 11 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 8112 mask 11 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 8112 mask 11 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 8112 mask 11 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 8112 mask 11 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 8112 mask 11 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 8112 mask 11 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 8112 mask 11 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 8112 mask 11 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 8112 mask 11 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 8112 mask 11 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 8112 mask 11 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 8112 mask 11 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 8112 mask 11 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 8112 mask 11 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 8112 mask 11 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 8112 mask 11 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 8112 mask 11 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 8112 mask 11 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 8112 mask 11 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 8112 mask 11 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 8112 mask 11 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 8112 mask 11 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 8112 mask 11 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 8112 mask 11 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 8112 mask 11 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 8112 mask 11 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 8112 mask 11 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 8112 mask 11 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 8112 mask 11 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 8112 mask 11 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 8112 mask 11 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 8112 mask 12 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 8112 mask 12 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 8112 mask 12 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 8112 mask 12 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 8112 mask 12 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 8112 mask 12 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 8112 mask 12 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 8112 mask 12 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 8112 mask 12 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 8112 mask 12 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 8112 mask 12 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 8112 mask 12 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 8112 mask 12 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 8112 mask 12 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 8112 mask 12 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 8112 mask 12 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 8112 mask 12 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 8112 mask 12 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 8112 mask 12 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 8112 mask 12 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 8112 mask 12 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 8112 mask 12 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 8112 mask 12 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 8112 mask 12 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 8112 mask 12 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 8112 mask 12 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 8112 mask 12 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 8112 mask 12 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 8112 mask 12 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 8112 mask 12 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 8112 mask 12 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 8112 mask 12 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 8112 mask 12 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 8112 mask 12 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 8112 mask 12 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 8112 mask 12 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 8112 mask 12 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 8112 mask 12 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 8112 mask 12 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 8112 mask 12 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 8112 mask 12 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 8112 mask 12 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 8112 mask 12 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 8112 mask 12 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 8112 mask 12 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 8112 mask 12 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 8112 mask 12 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 8112 mask 12 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 8112 mask 12 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 8112 mask 12 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 8112 mask 12 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 8112 mask 12 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 8112 mask 12 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 8112 mask 12 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 8112 mask 12 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 8112 mask 12 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 8112 mask 12 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 8112 mask 12 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 8112 mask 12 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 8112 mask 12 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 8112 mask 12 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 8112 mask 12 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 8112 mask 12 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 8112 mask 12 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 8112 mask 12 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 8112 mask 12 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 8112 mask 12 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 8112 mask 12 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 8112 mask 12 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 8112 mask 12 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 8112 mask 12 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 8112 mask 12 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 8112 mask 12 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 8112 mask 12 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 8112 mask 12 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 8112 mask 12 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 8112 mask 12 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 8112 mask 12 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 8112 mask 12 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 8112 mask 12 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 8112 mask 12 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 8112 mask 12 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 8112 mask 12 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 8112 mask 12 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 8112 mask 12 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 8112 mask 12 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 8112 mask 12 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 8112 mask 12 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 8112 mask 12 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 8112 mask 12 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 8112 mask 12 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 8112 mask 12 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 8112 mask 12 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 8112 mask 12 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 8112 mask 12 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 8112 mask 12 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 8112 mask 12 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 8112 mask 12 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 8112 mask 12 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 8112 mask 12 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 8112 mask 12 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 8112 mask 12 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 8112 mask 12 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 8112 mask 12 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 8112 mask 13 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 8112 mask 13 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 8112 mask 13 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 8112 mask 13 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 8112 mask 13 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 8112 mask 13 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 8112 mask 13 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 8112 mask 13 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 8112 mask 13 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 8112 mask 13 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 8112 mask 13 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 8112 mask 13 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 8112 mask 13 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 8112 mask 13 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 8112 mask 13 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 8112 mask 13 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 8112 mask 13 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 8112 mask 13 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 8112 mask 13 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 8112 mask 13 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 8112 mask 13 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 8112 mask 13 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 8112 mask 13 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 8112 mask 13 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 8112 mask 13 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 8112 mask 13 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 8112 mask 13 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 8112 mask 13 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 8112 mask 13 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 8112 mask 13 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 8112 mask 13 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 8112 mask 13 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 8112 mask 13 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 8112 mask 13 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 8112 mask 13 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 8112 mask 13 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 8112 mask 13 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 8112 mask 13 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 8112 mask 13 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 8112 mask 13 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 8112 mask 13 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 8112 mask 13 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 8112 mask 13 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 8112 mask 13 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 8112 mask 13 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 8112 mask 13 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 8112 mask 13 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 8112 mask 13 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 8112 mask 13 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 8112 mask 13 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 8112 mask 13 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 8112 mask 13 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 8112 mask 13 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 8112 mask 13 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 8112 mask 13 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 8112 mask 13 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 8112 mask 13 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 8112 mask 13 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 8112 mask 13 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 8112 mask 13 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 8112 mask 13 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 8112 mask 13 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 8112 mask 13 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 8112 mask 13 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 8112 mask 13 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 8112 mask 13 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 8112 mask 13 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 8112 mask 13 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 8112 mask 13 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 8112 mask 13 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 8112 mask 13 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 8112 mask 13 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 8112 mask 13 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 8112 mask 13 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 8112 mask 13 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 8112 mask 13 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 8112 mask 13 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 8112 mask 13 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 8112 mask 13 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 8112 mask 13 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 8112 mask 13 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 8112 mask 13 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 8112 mask 14 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 8112 mask 14 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 8112 mask 14 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 8112 mask 14 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 8112 mask 14 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 8112 mask 14 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 8112 mask 14 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 8112 mask 14 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 8112 mask 14 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 8112 mask 14 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 8112 mask 14 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 8112 mask 14 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 8112 mask 14 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 8112 mask 14 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 8112 mask 14 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 8112 mask 14 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 8112 mask 14 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 8112 mask 14 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 8112 mask 14 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 8112 mask 14 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 8112 mask 14 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 8112 mask 14 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 8112 mask 14 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 8112 mask 14 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 8112 mask 14 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 8112 mask 14 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 8112 mask 14 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 8112 mask 14 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 8112 mask 14 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 8112 mask 14 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 8112 mask 14 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 8112 mask 14 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 8112 mask 14 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 8112 mask 14 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 8112 mask 14 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 8112 mask 14 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 8112 mask 14 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 8112 mask 14 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 8112 mask 14 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 8112 mask 14 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 8112 mask 14 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 8112 mask 14 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 8112 mask 14 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 8112 mask 14 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 8112 mask 14 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 8112 mask 14 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 8112 mask 14 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 8112 mask 14 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 8112 mask 14 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 8112 mask 14 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 8112 mask 14 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 8112 mask 14 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 8112 mask 14 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 8112 mask 14 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 8112 mask 14 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 8112 mask 14 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 8112 mask 14 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 8112 mask 14 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 8112 mask 14 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 8112 mask 14 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 8112 mask 14 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 8112 mask 14 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 8112 mask 14 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 8112 mask 14 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 8112 mask 14 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 8112 mask 14 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 8112 mask 15 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 8112 mask 15 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 8112 mask 15 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 8112 mask 15 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 8112 mask 15 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 8112 mask 15 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 8112 mask 15 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 8112 mask 15 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 8112 mask 15 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 8112 mask 15 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 8112 mask 15 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 8112 mask 15 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 8112 mask 15 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 8112 mask 15 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 8112 mask 15 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 8112 mask 15 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 8112 mask 15 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 8112 mask 15 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 8112 mask 15 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 8112 mask 15 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 8112 mask 15 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 8112 mask 15 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 8112 mask 15 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 8112 mask 15 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 8112 mask 15 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 8112 mask 15 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 8112 mask 15 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 8112 mask 15 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 8112 mask 15 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 8112 mask 15 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 8112 mask 15 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 8112 mask 15 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 8112 mask 15 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 8112 mask 15 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 8112 mask 15 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 8112 mask 15 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 8112 mask 15 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 8112 mask 15 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 8112 mask 15 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 8112 mask 15 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 8112 mask 15 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 8112 mask 15 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 8112 mask 15 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 8112 mask 15 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 8112 mask 15 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 8112 mask 15 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 8112 mask 15 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 8112 mask 15 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 8112 mask 15 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 8112 mask 15 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 8112 mask 15 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 8112 mask 15 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 8112 mask 15 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 8112 mask 15 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 8112 mask 16 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 8112 mask 16 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 8112 mask 16 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 8112 mask 16 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 8112 mask 16 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 8112 mask 16 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 8112 mask 16 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 8112 mask 16 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 8112 mask 16 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 8112 mask 16 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 8112 mask 16 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 8112 mask 16 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 8112 mask 16 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 8112 mask 16 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 8112 mask 16 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 8112 mask 16 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 8112 mask 16 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 8112 mask 16 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 8112 mask 16 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 8112 mask 16 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 8112 mask 16 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 8112 mask 16 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 8112 mask 16 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 8112 mask 16 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 8112 mask 16 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 8112 mask 16 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 8112 mask 16 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 8112 mask 16 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 8112 mask 16 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 8112 mask 16 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 8112 mask 16 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 8112 mask 16 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 8112 mask 16 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 8112 mask 16 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 8112 mask 16 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 8112 mask 16 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 8112 mask 16 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 8112 mask 16 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 8112 mask 16 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 8112 mask 16 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 8112 mask 16 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 8112 mask 16 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 8112 mask 16 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 8112 mask 16 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 8112 mask 16 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 8112 mask 16 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 8112 mask 17 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 8112 mask 17 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 8112 mask 17 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 8112 mask 17 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 8112 mask 17 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 8112 mask 17 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 8112 mask 17 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 8112 mask 17 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 8112 mask 17 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 8112 mask 17 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 8112 mask 17 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 8112 mask 17 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 8112 mask 17 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 8112 mask 17 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 8112 mask 17 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 8112 mask 17 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 8112 mask 17 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 8112 mask 17 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 8112 mask 17 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 8112 mask 17 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 8112 mask 17 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 8112 mask 17 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 8112 mask 17 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 8112 mask 17 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 8112 mask 17 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 8112 mask 17 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 8112 mask 17 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 8112 mask 17 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 8112 mask 17 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 8112 mask 17 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 8112 mask 17 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 8112 mask 17 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 8112 mask 17 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 8112 mask 17 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 8112 mask 17 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 8112 mask 17 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 8112 mask 17 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 8112 mask 17 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 8112 mask 18 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 8112 mask 18 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 8112 mask 18 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 8112 mask 18 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 8112 mask 18 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 8112 mask 18 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 8112 mask 18 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 8112 mask 18 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 8112 mask 18 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 8112 mask 18 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 8112 mask 18 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 8112 mask 18 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 8112 mask 18 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 8112 mask 18 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 8112 mask 18 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 8112 mask 18 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 8112 mask 18 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 8112 mask 18 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 8112 mask 18 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 8112 mask 18 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 8112 mask 18 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 8112 mask 18 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 8112 mask 18 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 8112 mask 18 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 8112 mask 18 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 8112 mask 18 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 8112 mask 18 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 8112 mask 18 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 8112 mask 18 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 8112 mask 18 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 8112 mask 19 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 8112 mask 19 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 8112 mask 19 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 8112 mask 19 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 8112 mask 19 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 8112 mask 19 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 8112 mask 19 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 8112 mask 19 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 8112 mask 19 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 8112 mask 19 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 8112 mask 19 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 8112 mask 19 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 8112 mask 19 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 8112 mask 19 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 8112 mask 19 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 8112 mask 19 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 8112 mask 19 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 8112 mask 19 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 8112 mask 19 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 8112 mask 19 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 8112 mask 19 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 8112 mask 19 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 8112 mask 19 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 8112 mask 19 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 8112 mask 19 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 8112 mask 19 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 8112 mask 19 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 8112 mask 19 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 8112 mask 20 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 8112 mask 20 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 8112 mask 20 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 8112 mask 20 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 8112 mask 20 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 8112 mask 20 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 8112 mask 20 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 8112 mask 20 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 8112 mask 20 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 8112 mask 20 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 8112 mask 20 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 8112 mask 20 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 8112 mask 20 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 8112 mask 20 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 8112 mask 20 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 8112 mask 20 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 8112 mask 20 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 8112 mask 20 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 8112 mask 20 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 8112 mask 20 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 8112 mask 20 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 8112 mask 20 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 8112 mask 20 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 8112 mask 20 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 8112 mask 21 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 8112 mask 21 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 8112 mask 21 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 8112 mask 21 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 8112 mask 21 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 8112 mask 21 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 8112 mask 21 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 8112 mask 21 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 8112 mask 21 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 8112 mask 21 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 8112 mask 21 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 8112 mask 21 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 8112 mask 21 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 8112 mask 21 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 8112 mask 21 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 8112 mask 21 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 8112 mask 21 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 8112 mask 21 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 8112 mask 21 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 8112 mask 21 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 8112 mask 22 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 8112 mask 22 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 8112 mask 22 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 8112 mask 22 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 8112 mask 22 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 8112 mask 22 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 8112 mask 22 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 8112 mask 22 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 8112 mask 22 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 8112 mask 22 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 8112 mask 22 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 8112 mask 22 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 8112 mask 22 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 8112 mask 22 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 8112 mask 22 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 8112 mask 22 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 8112 mask 23 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 8112 mask 23 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 8112 mask 23 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 8112 mask 23 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 8112 mask 23 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 8112 mask 23 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 8112 mask 23 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 8112 mask 23 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 8112 mask 23 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 8112 mask 23 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 8112 mask 23 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 8112 mask 23 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 8112 mask 23 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 8112 mask 23 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 8112 mask 23 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 8112 mask 23 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 8112 mask 24 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 8112 mask 24 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 8112 mask 24 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 8112 mask 24 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 8112 mask 24 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 8112 mask 24 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 8112 mask 24 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 8112 mask 24 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 8112 mask 24 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 8112 mask 24 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 8112 mask 24 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 8112 mask 24 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 8112 mask 24 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 8112 mask 24 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 8112 mask 25 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 8112 mask 25 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 8112 mask 25 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 8112 mask 25 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 8112 mask 25 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 8112 mask 25 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 8112 mask 25 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 8112 mask 25 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 8112 mask 25 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 8112 mask 25 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 8112 mask 25 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 8112 mask 25 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 8112 mask 26 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 8112 mask 26 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 8112 mask 26 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 8112 mask 26 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 8112 mask 26 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 8112 mask 26 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 8112 mask 26 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 8112 mask 26 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 8112 mask 26 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 8112 mask 26 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 8112 mask 27 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 8112 mask 27 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 8112 mask 27 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 8112 mask 27 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 8112 mask 27 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 8112 mask 27 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 8112 mask 27 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 8112 mask 27 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 8112 mask 27 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 8112 mask 27 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 8112 mask 28 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 8112 mask 28 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 8112 mask 28 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 8112 mask 28 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 8112 mask 28 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 8112 mask 28 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 8112 mask 28 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 8112 mask 28 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 8112 mask 29 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 8112 mask 29 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 8112 mask 29 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 8112 mask 29 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 8112 mask 29 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 8112 mask 29 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 8112 mask 29 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 8112 mask 29 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 8112 mask 30 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 8112 mask 30 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z320 : State := eval% ((advance 8112 mask 30 z319).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step319 : advance 8112 mask 30 z319 = some z320 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z321 : State := eval% ((advance 8112 mask 30 z320).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step320 : advance 8112 mask 30 z320 = some z321 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z322 : State := eval% ((advance 8112 mask 30 z321).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step321 : advance 8112 mask 30 z321 = some z322 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z323 : State := eval% ((advance 8112 mask 31 z322).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step322 : advance 8112 mask 31 z322 = some z323 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z324 : State := eval% ((advance 8112 mask 31 z323).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step323 : advance 8112 mask 31 z323 = some z324 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z325 : State := eval% ((advance 8112 mask 31 z324).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step324 : advance 8112 mask 31 z324 = some z325 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z326 : State := eval% ((advance 8112 mask 32 z325).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step325 : advance 8112 mask 32 z325 = some z326 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z327 : State := eval% ((advance 8112 mask 32 z326).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step326 : advance 8112 mask 32 z326 = some z327 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z328 : State := eval% ((advance 8112 mask 32 z327).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step327 : advance 8112 mask 32 z327 = some z328 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z329 : State := eval% ((advance 8112 mask 33 z328).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step328 : advance 8112 mask 33 z328 = some z329 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z330 : State := eval% ((advance 8112 mask 33 z329).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step329 : advance 8112 mask 33 z329 = some z330 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z331 : State := eval% ((advance 8112 mask 34 z330).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step330 : advance 8112 mask 34 z330 = some z331 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 : State := eval% ((advance 8112 mask 34 z331).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step331 : advance 8112 mask 34 z331 = some z332 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z333 : State := eval% ((advance 8112 mask 34 z332).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step332 : advance 8112 mask 34 z332 = some z333 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 : State := eval% ((advance 8112 mask 35 z333).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step333 : advance 8112 mask 35 z333 = some z334 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 : State := eval% ((advance 8112 mask 35 z334).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step334 : advance 8112 mask 35 z334 = some z335 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 : State := eval% ((advance 8112 mask 36 z335).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step335 : advance 8112 mask 36 z335 = some z336 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z337 : State := eval% ((advance 8112 mask 36 z336).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step336 : advance 8112 mask 36 z336 = some z337 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 : State := eval% ((advance 8112 mask 37 z337).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step337 : advance 8112 mask 37 z337 = some z338 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 : State := eval% ((advance 8112 mask 37 z338).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step338 : advance 8112 mask 37 z338 = some z339 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 : State := eval% ((advance 8112 mask 38 z339).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step339 : advance 8112 mask 38 z339 = some z340 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z341 : State := eval% ((advance 8112 mask 38 z340).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step340 : advance 8112 mask 38 z340 = some z341 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 : State := eval% ((advance 8112 mask 39 z341).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step341 : advance 8112 mask 39 z341 = some z342 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z343 : State := eval% ((advance 8112 mask 40 z342).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step342 : advance 8112 mask 40 z342 = some z343 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z344 : State := eval% ((advance 8112 mask 40 z343).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step343 : advance 8112 mask 40 z343 = some z344 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z345 : State := eval% ((advance 8112 mask 41 z344).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step344 : advance 8112 mask 41 z344 = some z345 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 : State := eval% ((advance 8112 mask 42 z345).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step345 : advance 8112 mask 42 z345 = some z346 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z347 : State := eval% ((advance 8112 mask 42 z346).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step346 : advance 8112 mask 42 z346 = some z347 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 : State := eval% ((advance 8112 mask 43 z347).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step347 : advance 8112 mask 43 z347 = some z348 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z349 : State := eval% ((advance 8112 mask 44 z348).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step348 : advance 8112 mask 44 z348 = some z349 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 : State := eval% ((advance 8112 mask 45 z349).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step349 : advance 8112 mask 45 z349 = some z350 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z351 : State := eval% ((advance 8112 mask 46 z350).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step350 : advance 8112 mask 46 z350 = some z351 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z352 : State := eval% ((advance 8112 mask 47 z351).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step351 : advance 8112 mask 47 z351 = some z352 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z353 : State := eval% ((advance 8112 mask 48 z352).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step352 : advance 8112 mask 48 z352 = some z353 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z354 : State := eval% ((advance 8112 mask 49 z353).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step353 : advance 8112 mask 49 z353 = some z354 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z355 : State := eval% ((advance 8112 mask 51 z354).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step354 : advance 8112 mask 51 z354 = some z355 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 : State := eval% ((advance 8112 mask 52 z355).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step355 : advance 8112 mask 52 z355 = some z356 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 : State := eval% ((advance 8112 mask 54 z356).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step356 : advance 8112 mask 54 z356 = some z357 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 : State := eval% ((advance 8112 mask 55 z357).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step357 : advance 8112 mask 55 z357 = some z358 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 : State := eval% ((advance 8112 mask 57 z358).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step358 : advance 8112 mask 57 z358 = some z359 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z360 : State := eval% ((advance 8112 mask 59 z359).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step359 : advance 8112 mask 59 z359 = some z360 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z361 : State := eval% ((advance 8112 mask 61 z360).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step360 : advance 8112 mask 61 z360 = some z361 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z362 : State := eval% ((advance 8112 mask 64 z361).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step361 : advance 8112 mask 64 z361 = some z362 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z363 : State := eval% ((advance 8112 mask 67 z362).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step362 : advance 8112 mask 67 z362 = some z363 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z364 : State := eval% ((advance 8112 mask 70 z363).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step363 : advance 8112 mask 70 z363 = some z364 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 : State := eval% ((advance 8112 mask 74 z364).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step364 : advance 8112 mask 74 z364 = some z365 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z366 : State := eval% ((advance 8112 mask 78 z365).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step365 : advance 8112 mask 78 z365 = some z366 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z367 : State := eval% ((advance 8112 mask 84 z366).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step366 : advance 8112 mask 84 z366 = some z367 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z368 : State := eval% ((advance 8112 mask 90 z367).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step367 : advance 8112 mask 90 z367 = some z368 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z369 : State := eval% ((advance 8112 mask 98 z368).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step368 : advance 8112 mask 98 z368 = some z369 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z370 : State := eval% ((advance 8112 mask 109 z369).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step369 : advance 8112 mask 109 z369 = some z370 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z371 : State := eval% ((advance 8112 mask 125 z370).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step370 : advance 8112 mask 125 z370 = some z371 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z372 : State := eval% ((advance 8112 mask 149 z371).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step371 : advance 8112 mask 149 z371 = some z372 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z373 : State := eval% ((advance 8112 mask 193 z372).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step372 : advance 8112 mask 193 z372 = some z373 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z374 : State := eval% ((advance 8112 mask 309 z373).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step373 : advance 8112 mask 309 z373 = some z374 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 8112 mask 1 z374 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 26 26 131 P 8382 ops=true :=
  PivotSteps.verify_of_pass 12 26 26 131 P 8382 ops (by decide) (by decide)
    (PivotSteps.append 8112 mask 11 8371 z0 z1 step0 (PivotSteps.append 8112 mask 11 8360 z1 z2 step1 (PivotSteps.append 8112 mask 11 8349 z2 z3 step2 (PivotSteps.append 8112 mask 11 8338 z3 z4 step3 (PivotSteps.append 8112 mask 11 8327 z4 z5 step4 (PivotSteps.append 8112 mask 11 8316 z5 z6 step5 (PivotSteps.append 8112 mask 11 8305 z6 z7 step6 (PivotSteps.append 8112 mask 11 8294 z7 z8 step7 (PivotSteps.append 8112 mask 11 8283 z8 z9 step8 (PivotSteps.append 8112 mask 11 8272 z9 z10 step9 (PivotSteps.append 8112 mask 11 8261 z10 z11 step10 (PivotSteps.append 8112 mask 11 8250 z11 z12 step11 (PivotSteps.append 8112 mask 11 8239 z12 z13 step12 (PivotSteps.append 8112 mask 11 8228 z13 z14 step13 (PivotSteps.append 8112 mask 11 8217 z14 z15 step14 (PivotSteps.append 8112 mask 11 8206 z15 z16 step15 (PivotSteps.append 8112 mask 11 8195 z16 z17 step16 (PivotSteps.append 8112 mask 11 8184 z17 z18 step17 (PivotSteps.append 8112 mask 11 8173 z18 z19 step18 (PivotSteps.append 8112 mask 11 8162 z19 z20 step19 (PivotSteps.append 8112 mask 11 8151 z20 z21 step20 (PivotSteps.append 8112 mask 11 8140 z21 z22 step21 (PivotSteps.append 8112 mask 11 8129 z22 z23 step22 (PivotSteps.append 8112 mask 11 8118 z23 z24 step23 (PivotSteps.append 8112 mask 11 8107 z24 z25 step24 (PivotSteps.append 8112 mask 12 8095 z25 z26 step25 (PivotSteps.append 8112 mask 12 8083 z26 z27 step26 (PivotSteps.append 8112 mask 12 8071 z27 z28 step27 (PivotSteps.append 8112 mask 12 8059 z28 z29 step28 (PivotSteps.append 8112 mask 12 8047 z29 z30 step29 (PivotSteps.append 8112 mask 12 8035 z30 z31 step30 (PivotSteps.append 8112 mask 12 8023 z31 z32 step31 (PivotSteps.append 8112 mask 12 8011 z32 z33 step32 (PivotSteps.append 8112 mask 12 7999 z33 z34 step33 (PivotSteps.append 8112 mask 12 7987 z34 z35 step34 (PivotSteps.append 8112 mask 12 7975 z35 z36 step35 (PivotSteps.append 8112 mask 12 7963 z36 z37 step36 (PivotSteps.append 8112 mask 12 7951 z37 z38 step37 (PivotSteps.append 8112 mask 12 7939 z38 z39 step38 (PivotSteps.append 8112 mask 12 7927 z39 z40 step39 (PivotSteps.append 8112 mask 12 7915 z40 z41 step40 (PivotSteps.append 8112 mask 12 7903 z41 z42 step41 (PivotSteps.append 8112 mask 12 7891 z42 z43 step42 (PivotSteps.append 8112 mask 12 7879 z43 z44 step43 (PivotSteps.append 8112 mask 12 7867 z44 z45 step44 (PivotSteps.append 8112 mask 12 7855 z45 z46 step45 (PivotSteps.append 8112 mask 12 7843 z46 z47 step46 (PivotSteps.append 8112 mask 12 7831 z47 z48 step47 (PivotSteps.append 8112 mask 12 7819 z48 z49 step48 (PivotSteps.append 8112 mask 12 7807 z49 z50 step49 (PivotSteps.append 8112 mask 12 7795 z50 z51 step50 (PivotSteps.append 8112 mask 12 7783 z51 z52 step51 (PivotSteps.append 8112 mask 12 7771 z52 z53 step52 (PivotSteps.append 8112 mask 12 7759 z53 z54 step53 (PivotSteps.append 8112 mask 12 7747 z54 z55 step54 (PivotSteps.append 8112 mask 12 7735 z55 z56 step55 (PivotSteps.append 8112 mask 12 7723 z56 z57 step56 (PivotSteps.append 8112 mask 12 7711 z57 z58 step57 (PivotSteps.append 8112 mask 12 7699 z58 z59 step58 (PivotSteps.append 8112 mask 12 7687 z59 z60 step59 (PivotSteps.append 8112 mask 12 7675 z60 z61 step60 (PivotSteps.append 8112 mask 12 7663 z61 z62 step61 (PivotSteps.append 8112 mask 12 7651 z62 z63 step62 (PivotSteps.append 8112 mask 12 7639 z63 z64 step63 (PivotSteps.append 8112 mask 12 7627 z64 z65 step64 (PivotSteps.append 8112 mask 12 7615 z65 z66 step65 (PivotSteps.append 8112 mask 12 7603 z66 z67 step66 (PivotSteps.append 8112 mask 12 7591 z67 z68 step67 (PivotSteps.append 8112 mask 12 7579 z68 z69 step68 (PivotSteps.append 8112 mask 12 7567 z69 z70 step69 (PivotSteps.append 8112 mask 12 7555 z70 z71 step70 (PivotSteps.append 8112 mask 12 7543 z71 z72 step71 (PivotSteps.append 8112 mask 12 7531 z72 z73 step72 (PivotSteps.append 8112 mask 12 7519 z73 z74 step73 (PivotSteps.append 8112 mask 12 7507 z74 z75 step74 (PivotSteps.append 8112 mask 12 7495 z75 z76 step75 (PivotSteps.append 8112 mask 12 7483 z76 z77 step76 (PivotSteps.append 8112 mask 13 7470 z77 z78 step77 (PivotSteps.append 8112 mask 13 7457 z78 z79 step78 (PivotSteps.append 8112 mask 13 7444 z79 z80 step79 (PivotSteps.append 8112 mask 13 7431 z80 z81 step80 (PivotSteps.append 8112 mask 13 7418 z81 z82 step81 (PivotSteps.append 8112 mask 13 7405 z82 z83 step82 (PivotSteps.append 8112 mask 13 7392 z83 z84 step83 (PivotSteps.append 8112 mask 13 7379 z84 z85 step84 (PivotSteps.append 8112 mask 13 7366 z85 z86 step85 (PivotSteps.append 8112 mask 13 7353 z86 z87 step86 (PivotSteps.append 8112 mask 13 7340 z87 z88 step87 (PivotSteps.append 8112 mask 13 7327 z88 z89 step88 (PivotSteps.append 8112 mask 13 7314 z89 z90 step89 (PivotSteps.append 8112 mask 13 7301 z90 z91 step90 (PivotSteps.append 8112 mask 13 7288 z91 z92 step91 (PivotSteps.append 8112 mask 13 7275 z92 z93 step92 (PivotSteps.append 8112 mask 13 7262 z93 z94 step93 (PivotSteps.append 8112 mask 13 7249 z94 z95 step94 (PivotSteps.append 8112 mask 13 7236 z95 z96 step95 (PivotSteps.append 8112 mask 13 7223 z96 z97 step96 (PivotSteps.append 8112 mask 13 7210 z97 z98 step97 (PivotSteps.append 8112 mask 13 7197 z98 z99 step98 (PivotSteps.append 8112 mask 13 7184 z99 z100 step99 (PivotSteps.append 8112 mask 13 7171 z100 z101 step100 (PivotSteps.append 8112 mask 13 7158 z101 z102 step101 (PivotSteps.append 8112 mask 13 7145 z102 z103 step102 (PivotSteps.append 8112 mask 13 7132 z103 z104 step103 (PivotSteps.append 8112 mask 13 7119 z104 z105 step104 (PivotSteps.append 8112 mask 13 7106 z105 z106 step105 (PivotSteps.append 8112 mask 13 7093 z106 z107 step106 (PivotSteps.append 8112 mask 13 7080 z107 z108 step107 (PivotSteps.append 8112 mask 13 7067 z108 z109 step108 (PivotSteps.append 8112 mask 13 7054 z109 z110 step109 (PivotSteps.append 8112 mask 13 7041 z110 z111 step110 (PivotSteps.append 8112 mask 13 7028 z111 z112 step111 (PivotSteps.append 8112 mask 13 7015 z112 z113 step112 (PivotSteps.append 8112 mask 13 7002 z113 z114 step113 (PivotSteps.append 8112 mask 13 6989 z114 z115 step114 (PivotSteps.append 8112 mask 13 6976 z115 z116 step115 (PivotSteps.append 8112 mask 13 6963 z116 z117 step116 (PivotSteps.append 8112 mask 13 6950 z117 z118 step117 (PivotSteps.append 8112 mask 14 6936 z118 z119 step118 (PivotSteps.append 8112 mask 14 6922 z119 z120 step119 (PivotSteps.append 8112 mask 14 6908 z120 z121 step120 (PivotSteps.append 8112 mask 14 6894 z121 z122 step121 (PivotSteps.append 8112 mask 14 6880 z122 z123 step122 (PivotSteps.append 8112 mask 14 6866 z123 z124 step123 (PivotSteps.append 8112 mask 14 6852 z124 z125 step124 (PivotSteps.append 8112 mask 14 6838 z125 z126 step125 (PivotSteps.append 8112 mask 14 6824 z126 z127 step126 (PivotSteps.append 8112 mask 14 6810 z127 z128 step127 (PivotSteps.append 8112 mask 14 6796 z128 z129 step128 (PivotSteps.append 8112 mask 14 6782 z129 z130 step129 (PivotSteps.append 8112 mask 14 6768 z130 z131 step130 (PivotSteps.append 8112 mask 14 6754 z131 z132 step131 (PivotSteps.append 8112 mask 14 6740 z132 z133 step132 (PivotSteps.append 8112 mask 14 6726 z133 z134 step133 (PivotSteps.append 8112 mask 14 6712 z134 z135 step134 (PivotSteps.append 8112 mask 14 6698 z135 z136 step135 (PivotSteps.append 8112 mask 14 6684 z136 z137 step136 (PivotSteps.append 8112 mask 14 6670 z137 z138 step137 (PivotSteps.append 8112 mask 14 6656 z138 z139 step138 (PivotSteps.append 8112 mask 14 6642 z139 z140 step139 (PivotSteps.append 8112 mask 14 6628 z140 z141 step140 (PivotSteps.append 8112 mask 14 6614 z141 z142 step141 (PivotSteps.append 8112 mask 14 6600 z142 z143 step142 (PivotSteps.append 8112 mask 14 6586 z143 z144 step143 (PivotSteps.append 8112 mask 14 6572 z144 z145 step144 (PivotSteps.append 8112 mask 14 6558 z145 z146 step145 (PivotSteps.append 8112 mask 14 6544 z146 z147 step146 (PivotSteps.append 8112 mask 14 6530 z147 z148 step147 (PivotSteps.append 8112 mask 14 6516 z148 z149 step148 (PivotSteps.append 8112 mask 14 6502 z149 z150 step149 (PivotSteps.append 8112 mask 14 6488 z150 z151 step150 (PivotSteps.append 8112 mask 15 6473 z151 z152 step151 (PivotSteps.append 8112 mask 15 6458 z152 z153 step152 (PivotSteps.append 8112 mask 15 6443 z153 z154 step153 (PivotSteps.append 8112 mask 15 6428 z154 z155 step154 (PivotSteps.append 8112 mask 15 6413 z155 z156 step155 (PivotSteps.append 8112 mask 15 6398 z156 z157 step156 (PivotSteps.append 8112 mask 15 6383 z157 z158 step157 (PivotSteps.append 8112 mask 15 6368 z158 z159 step158 (PivotSteps.append 8112 mask 15 6353 z159 z160 step159 (PivotSteps.append 8112 mask 15 6338 z160 z161 step160 (PivotSteps.append 8112 mask 15 6323 z161 z162 step161 (PivotSteps.append 8112 mask 15 6308 z162 z163 step162 (PivotSteps.append 8112 mask 15 6293 z163 z164 step163 (PivotSteps.append 8112 mask 15 6278 z164 z165 step164 (PivotSteps.append 8112 mask 15 6263 z165 z166 step165 (PivotSteps.append 8112 mask 15 6248 z166 z167 step166 (PivotSteps.append 8112 mask 15 6233 z167 z168 step167 (PivotSteps.append 8112 mask 15 6218 z168 z169 step168 (PivotSteps.append 8112 mask 15 6203 z169 z170 step169 (PivotSteps.append 8112 mask 15 6188 z170 z171 step170 (PivotSteps.append 8112 mask 15 6173 z171 z172 step171 (PivotSteps.append 8112 mask 15 6158 z172 z173 step172 (PivotSteps.append 8112 mask 15 6143 z173 z174 step173 (PivotSteps.append 8112 mask 15 6128 z174 z175 step174 (PivotSteps.append 8112 mask 15 6113 z175 z176 step175 (PivotSteps.append 8112 mask 15 6098 z176 z177 step176 (PivotSteps.append 8112 mask 15 6083 z177 z178 step177 (PivotSteps.append 8112 mask 16 6067 z178 z179 step178 (PivotSteps.append 8112 mask 16 6051 z179 z180 step179 (PivotSteps.append 8112 mask 16 6035 z180 z181 step180 (PivotSteps.append 8112 mask 16 6019 z181 z182 step181 (PivotSteps.append 8112 mask 16 6003 z182 z183 step182 (PivotSteps.append 8112 mask 16 5987 z183 z184 step183 (PivotSteps.append 8112 mask 16 5971 z184 z185 step184 (PivotSteps.append 8112 mask 16 5955 z185 z186 step185 (PivotSteps.append 8112 mask 16 5939 z186 z187 step186 (PivotSteps.append 8112 mask 16 5923 z187 z188 step187 (PivotSteps.append 8112 mask 16 5907 z188 z189 step188 (PivotSteps.append 8112 mask 16 5891 z189 z190 step189 (PivotSteps.append 8112 mask 16 5875 z190 z191 step190 (PivotSteps.append 8112 mask 16 5859 z191 z192 step191 (PivotSteps.append 8112 mask 16 5843 z192 z193 step192 (PivotSteps.append 8112 mask 16 5827 z193 z194 step193 (PivotSteps.append 8112 mask 16 5811 z194 z195 step194 (PivotSteps.append 8112 mask 16 5795 z195 z196 step195 (PivotSteps.append 8112 mask 16 5779 z196 z197 step196 (PivotSteps.append 8112 mask 16 5763 z197 z198 step197 (PivotSteps.append 8112 mask 16 5747 z198 z199 step198 (PivotSteps.append 8112 mask 16 5731 z199 z200 step199 (PivotSteps.append 8112 mask 16 5715 z200 z201 step200 (PivotSteps.append 8112 mask 17 5698 z201 z202 step201 (PivotSteps.append 8112 mask 17 5681 z202 z203 step202 (PivotSteps.append 8112 mask 17 5664 z203 z204 step203 (PivotSteps.append 8112 mask 17 5647 z204 z205 step204 (PivotSteps.append 8112 mask 17 5630 z205 z206 step205 (PivotSteps.append 8112 mask 17 5613 z206 z207 step206 (PivotSteps.append 8112 mask 17 5596 z207 z208 step207 (PivotSteps.append 8112 mask 17 5579 z208 z209 step208 (PivotSteps.append 8112 mask 17 5562 z209 z210 step209 (PivotSteps.append 8112 mask 17 5545 z210 z211 step210 (PivotSteps.append 8112 mask 17 5528 z211 z212 step211 (PivotSteps.append 8112 mask 17 5511 z212 z213 step212 (PivotSteps.append 8112 mask 17 5494 z213 z214 step213 (PivotSteps.append 8112 mask 17 5477 z214 z215 step214 (PivotSteps.append 8112 mask 17 5460 z215 z216 step215 (PivotSteps.append 8112 mask 17 5443 z216 z217 step216 (PivotSteps.append 8112 mask 17 5426 z217 z218 step217 (PivotSteps.append 8112 mask 17 5409 z218 z219 step218 (PivotSteps.append 8112 mask 17 5392 z219 z220 step219 (PivotSteps.append 8112 mask 18 5374 z220 z221 step220 (PivotSteps.append 8112 mask 18 5356 z221 z222 step221 (PivotSteps.append 8112 mask 18 5338 z222 z223 step222 (PivotSteps.append 8112 mask 18 5320 z223 z224 step223 (PivotSteps.append 8112 mask 18 5302 z224 z225 step224 (PivotSteps.append 8112 mask 18 5284 z225 z226 step225 (PivotSteps.append 8112 mask 18 5266 z226 z227 step226 (PivotSteps.append 8112 mask 18 5248 z227 z228 step227 (PivotSteps.append 8112 mask 18 5230 z228 z229 step228 (PivotSteps.append 8112 mask 18 5212 z229 z230 step229 (PivotSteps.append 8112 mask 18 5194 z230 z231 step230 (PivotSteps.append 8112 mask 18 5176 z231 z232 step231 (PivotSteps.append 8112 mask 18 5158 z232 z233 step232 (PivotSteps.append 8112 mask 18 5140 z233 z234 step233 (PivotSteps.append 8112 mask 18 5122 z234 z235 step234 (PivotSteps.append 8112 mask 19 5103 z235 z236 step235 (PivotSteps.append 8112 mask 19 5084 z236 z237 step236 (PivotSteps.append 8112 mask 19 5065 z237 z238 step237 (PivotSteps.append 8112 mask 19 5046 z238 z239 step238 (PivotSteps.append 8112 mask 19 5027 z239 z240 step239 (PivotSteps.append 8112 mask 19 5008 z240 z241 step240 (PivotSteps.append 8112 mask 19 4989 z241 z242 step241 (PivotSteps.append 8112 mask 19 4970 z242 z243 step242 (PivotSteps.append 8112 mask 19 4951 z243 z244 step243 (PivotSteps.append 8112 mask 19 4932 z244 z245 step244 (PivotSteps.append 8112 mask 19 4913 z245 z246 step245 (PivotSteps.append 8112 mask 19 4894 z246 z247 step246 (PivotSteps.append 8112 mask 19 4875 z247 z248 step247 (PivotSteps.append 8112 mask 19 4856 z248 z249 step248 (PivotSteps.append 8112 mask 20 4836 z249 z250 step249 (PivotSteps.append 8112 mask 20 4816 z250 z251 step250 (PivotSteps.append 8112 mask 20 4796 z251 z252 step251 (PivotSteps.append 8112 mask 20 4776 z252 z253 step252 (PivotSteps.append 8112 mask 20 4756 z253 z254 step253 (PivotSteps.append 8112 mask 20 4736 z254 z255 step254 (PivotSteps.append 8112 mask 20 4716 z255 z256 step255 (PivotSteps.append 8112 mask 20 4696 z256 z257 step256 (PivotSteps.append 8112 mask 20 4676 z257 z258 step257 (PivotSteps.append 8112 mask 20 4656 z258 z259 step258 (PivotSteps.append 8112 mask 20 4636 z259 z260 step259 (PivotSteps.append 8112 mask 20 4616 z260 z261 step260 (PivotSteps.append 8112 mask 21 4595 z261 z262 step261 (PivotSteps.append 8112 mask 21 4574 z262 z263 step262 (PivotSteps.append 8112 mask 21 4553 z263 z264 step263 (PivotSteps.append 8112 mask 21 4532 z264 z265 step264 (PivotSteps.append 8112 mask 21 4511 z265 z266 step265 (PivotSteps.append 8112 mask 21 4490 z266 z267 step266 (PivotSteps.append 8112 mask 21 4469 z267 z268 step267 (PivotSteps.append 8112 mask 21 4448 z268 z269 step268 (PivotSteps.append 8112 mask 21 4427 z269 z270 step269 (PivotSteps.append 8112 mask 21 4406 z270 z271 step270 (PivotSteps.append 8112 mask 22 4384 z271 z272 step271 (PivotSteps.append 8112 mask 22 4362 z272 z273 step272 (PivotSteps.append 8112 mask 22 4340 z273 z274 step273 (PivotSteps.append 8112 mask 22 4318 z274 z275 step274 (PivotSteps.append 8112 mask 22 4296 z275 z276 step275 (PivotSteps.append 8112 mask 22 4274 z276 z277 step276 (PivotSteps.append 8112 mask 22 4252 z277 z278 step277 (PivotSteps.append 8112 mask 22 4230 z278 z279 step278 (PivotSteps.append 8112 mask 23 4207 z279 z280 step279 (PivotSteps.append 8112 mask 23 4184 z280 z281 step280 (PivotSteps.append 8112 mask 23 4161 z281 z282 step281 (PivotSteps.append 8112 mask 23 4138 z282 z283 step282 (PivotSteps.append 8112 mask 23 4115 z283 z284 step283 (PivotSteps.append 8112 mask 23 4092 z284 z285 step284 (PivotSteps.append 8112 mask 23 4069 z285 z286 step285 (PivotSteps.append 8112 mask 23 4046 z286 z287 step286 (PivotSteps.append 8112 mask 24 4022 z287 z288 step287 (PivotSteps.append 8112 mask 24 3998 z288 z289 step288 (PivotSteps.append 8112 mask 24 3974 z289 z290 step289 (PivotSteps.append 8112 mask 24 3950 z290 z291 step290 (PivotSteps.append 8112 mask 24 3926 z291 z292 step291 (PivotSteps.append 8112 mask 24 3902 z292 z293 step292 (PivotSteps.append 8112 mask 24 3878 z293 z294 step293 (PivotSteps.append 8112 mask 25 3853 z294 z295 step294 (PivotSteps.append 8112 mask 25 3828 z295 z296 step295 (PivotSteps.append 8112 mask 25 3803 z296 z297 step296 (PivotSteps.append 8112 mask 25 3778 z297 z298 step297 (PivotSteps.append 8112 mask 25 3753 z298 z299 step298 (PivotSteps.append 8112 mask 25 3728 z299 z300 step299 (PivotSteps.append 8112 mask 26 3702 z300 z301 step300 (PivotSteps.append 8112 mask 26 3676 z301 z302 step301 (PivotSteps.append 8112 mask 26 3650 z302 z303 step302 (PivotSteps.append 8112 mask 26 3624 z303 z304 step303 (PivotSteps.append 8112 mask 26 3598 z304 z305 step304 (PivotSteps.append 8112 mask 27 3571 z305 z306 step305 (PivotSteps.append 8112 mask 27 3544 z306 z307 step306 (PivotSteps.append 8112 mask 27 3517 z307 z308 step307 (PivotSteps.append 8112 mask 27 3490 z308 z309 step308 (PivotSteps.append 8112 mask 27 3463 z309 z310 step309 (PivotSteps.append 8112 mask 28 3435 z310 z311 step310 (PivotSteps.append 8112 mask 28 3407 z311 z312 step311 (PivotSteps.append 8112 mask 28 3379 z312 z313 step312 (PivotSteps.append 8112 mask 28 3351 z313 z314 step313 (PivotSteps.append 8112 mask 29 3322 z314 z315 step314 (PivotSteps.append 8112 mask 29 3293 z315 z316 step315 (PivotSteps.append 8112 mask 29 3264 z316 z317 step316 (PivotSteps.append 8112 mask 29 3235 z317 z318 step317 (PivotSteps.append 8112 mask 30 3205 z318 z319 step318 (PivotSteps.append 8112 mask 30 3175 z319 z320 step319 (PivotSteps.append 8112 mask 30 3145 z320 z321 step320 (PivotSteps.append 8112 mask 30 3115 z321 z322 step321 (PivotSteps.append 8112 mask 31 3084 z322 z323 step322 (PivotSteps.append 8112 mask 31 3053 z323 z324 step323 (PivotSteps.append 8112 mask 31 3022 z324 z325 step324 (PivotSteps.append 8112 mask 32 2990 z325 z326 step325 (PivotSteps.append 8112 mask 32 2958 z326 z327 step326 (PivotSteps.append 8112 mask 32 2926 z327 z328 step327 (PivotSteps.append 8112 mask 33 2893 z328 z329 step328 (PivotSteps.append 8112 mask 33 2860 z329 z330 step329 (PivotSteps.append 8112 mask 34 2826 z330 z331 step330 (PivotSteps.append 8112 mask 34 2792 z331 z332 step331 (PivotSteps.append 8112 mask 34 2758 z332 z333 step332 (PivotSteps.append 8112 mask 35 2723 z333 z334 step333 (PivotSteps.append 8112 mask 35 2688 z334 z335 step334 (PivotSteps.append 8112 mask 36 2652 z335 z336 step335 (PivotSteps.append 8112 mask 36 2616 z336 z337 step336 (PivotSteps.append 8112 mask 37 2579 z337 z338 step337 (PivotSteps.append 8112 mask 37 2542 z338 z339 step338 (PivotSteps.append 8112 mask 38 2504 z339 z340 step339 (PivotSteps.append 8112 mask 38 2466 z340 z341 step340 (PivotSteps.append 8112 mask 39 2427 z341 z342 step341 (PivotSteps.append 8112 mask 40 2387 z342 z343 step342 (PivotSteps.append 8112 mask 40 2347 z343 z344 step343 (PivotSteps.append 8112 mask 41 2306 z344 z345 step344 (PivotSteps.append 8112 mask 42 2264 z345 z346 step345 (PivotSteps.append 8112 mask 42 2222 z346 z347 step346 (PivotSteps.append 8112 mask 43 2179 z347 z348 step347 (PivotSteps.append 8112 mask 44 2135 z348 z349 step348 (PivotSteps.append 8112 mask 45 2090 z349 z350 step349 (PivotSteps.append 8112 mask 46 2044 z350 z351 step350 (PivotSteps.append 8112 mask 47 1997 z351 z352 step351 (PivotSteps.append 8112 mask 48 1949 z352 z353 step352 (PivotSteps.append 8112 mask 49 1900 z353 z354 step353 (PivotSteps.append 8112 mask 51 1849 z354 z355 step354 (PivotSteps.append 8112 mask 52 1797 z355 z356 step355 (PivotSteps.append 8112 mask 54 1743 z356 z357 step356 (PivotSteps.append 8112 mask 55 1688 z357 z358 step357 (PivotSteps.append 8112 mask 57 1631 z358 z359 step358 (PivotSteps.append 8112 mask 59 1572 z359 z360 step359 (PivotSteps.append 8112 mask 61 1511 z360 z361 step360 (PivotSteps.append 8112 mask 64 1447 z361 z362 step361 (PivotSteps.append 8112 mask 67 1380 z362 z363 step362 (PivotSteps.append 8112 mask 70 1310 z363 z364 step363 (PivotSteps.append 8112 mask 74 1236 z364 z365 step364 (PivotSteps.append 8112 mask 78 1158 z365 z366 step365 (PivotSteps.append 8112 mask 84 1074 z366 z367 step366 (PivotSteps.append 8112 mask 90 984 z367 z368 step367 (PivotSteps.append 8112 mask 98 886 z368 z369 step368 (PivotSteps.append 8112 mask 109 777 z369 z370 step369 (PivotSteps.append 8112 mask 125 652 z370 z371 step370 (PivotSteps.append 8112 mask 149 503 z371 z372 step371 (PivotSteps.append 8112 mask 193 310 z372 z373 step372 (PivotSteps.append 8112 mask 309 1 z373 z374 step373 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex8112

namespace Friedland.Binary.Ex5819
def P : Array Point := #[(1730,3231672,6358183),(1824,3528011,339608),(531,8098907,4288884),(996,3396834,7702708),(1606,6961311,2544372),(1983,3997986,3003536),(1195,7479792,7617804),(448,4233621,1168313),(578,1172273,6340146),(195,5187256,6705875),(514,8281731,7631505),(1091,8244203,5915414),(1660,5049121,7567917),(301,2601707,828487),(1495,618597,7540003),(1742,5737674,2769896),(967,4696058,844743),(725,3642098,2652451),(1252,5372261,7658892),(419,8108482,4634905),(977,3713582,7258746),(1068,2185168,522440),(1649,7704642,4602824),(1876,117791,782422),(1474,7047196,3345575),(1455,6919302,6585458),(1369,5245110,9587),(1254,4140432,6946299),(1777,2794541,2046073),(1496,2728012,5902582),(1783,528351,1602787),(1879,4760626,1859788),(489,6738947,8116316),(292,6737558,4554930),(918,765175,674829),(2035,2684813,7340765),(1041,8371593,7825178),(1003,914844,2528719),(1129,2441846,5927067),(256,4592268,2791314),(1669,7736392,4532228),(417,8085264,6706081),(1236,4590499,4929290),(590,3732839,768666),(1222,6693565,3228785),(650,4828911,2030943),(595,1542403,1588730),(1683,1566401,276593),(1255,8231739,5508459),(533,3997432,579530),(184,5693550,6355243),(267,7354883,1254520),(1892,324149,7067069),(165,7534423,5866345),(1891,6957184,4534881),(1400,3282430,7028523),(1445,4400446,2312187),(1069,6808436,1975532),(1740,1805240,7508132),(1392,4947611,6922811),(1946,3518378,4862835),(564,3779598,4132693),(1353,5378749,8357217),(1435,7691861,8241476),(1625,2997817,690995),(665,5140398,967624),(997,4924740,5286060),(687,7089025,1597014),(498,135972,6136177),(556,982594,5916764),(452,3121068,6665446),(350,2789516,3574648),(1671,521709,843958),(1604,1227744,7174967),(1429,1835206,379451),(1674,4813938,5320109),(1864,7856097,4481178),(1234,5709196,620731),(55,1043910,5326766),(387,5086336,6963268),(1180,1004079,3281703),(188,3104959,6994795),(2009,973466,305279),(1241,181501,1632348),(1969,8142754,1551658),(1471,1039308,4020104),(432,6099821,6717150),(126,7859867,5698778),(47,4565378,3570350),(1271,851446,7012060),(533,587239,1852451),(148,5426807,2525488),(718,3658009,1512617),(126,4224810,3918581),(81,5003679,846589),(1433,8289918,3282263),(409,2182156,3007780),(1853,6137092,3944460),(1717,7569077,7704786),(1167,1421237,5852708),(1378,1706367,8108000),(1572,486967,6615662),(1385,1327151,7091936),(332,2871526,4441552),(514,983253,5006250),(1888,3710400,5583507)]
def ops : ℕ := 0x7ffe003fff8003ffe005002001800e009001002c01000a0070030020011007804fffe00d009005002a01700d805803201800d007003a01f0100078042022012008c04a027014809805002c01580b405403101700c005fffffff80c806803301b80d406c03801d00fc07203c01d80f807a04202181040800450238123ffe0440237ffc098049025812809a04f02801380a605202881600ae05402a81700b205602e81780b406302f81800cc05b03101840ca067fff81a40d406403581c40d806803681c00dc07203781d00e607503b01e00f407703c81ec0f807dfff81fc0fc08004082081080830430214118087045822411c088045023c120092046824412a09604b8250130099049827013409d04f7ffc13609f05082881460a0055029014a0a605382a01580a905582b415c0af05802c41640b305a82ebffe0b405b02e01720b705d82f017a0be06003081820bf061831418e0c806483101940cb063033019a0d0067033c1a20d30690353ffe0d506b83641b40dc06e83581bc0d806f83801b60e1072838c1ce0e207203981d00eb07483b01da0ee0757ffc1de0f207883cc1ec0f407803d41ee0f807e03e81f60ff07c83f41fc1020800414220104083041c2021030848420215fff085843021a113087043c22211208a045823011a08a847023611908f048422e11d0900488246125fff847c24812609484a025812709784a825613009704b426a13209884cc26c13409c84f427413709c04f027614109f050028413ffff85142861440a3052429614a0a3852029814d0a7054029e1510ab054c2b01520aa05542ae1590adfffc2b815d0af057c2b41620b085802c61640b305a02d21650b6059c2d416d0b805b82d61710b785c82e61740bc05d82ea1790bdfffc2f41770bf05f02fa17f0c086003081820c286183101870c4862c31e18a0c68644326194fff86303201960c7064832a1990cb866033c19a0ce068433e1a00d106903461a50d306a034e1ac0d6884442621210a085442c21810c86a842ffff10d086c43c21f10e0874442220111888844e228112889845422411488ac45a22c1187ffc45e23311a88b846423111b08dc46823811d08ec47223c11f88f447c24112009084862441238928492245123092049824d125893c35224efff89504a2250129094c4aa25612b89604b225a12d89744c825e12e09844c025f13189884d3fff13289984ce26a13609a04da26b13709bc4e227013989c84ea27613a09e04f227713d09ec4f827d14009f84fe2811410a0c5121ae1427ffc50c2851440a1c51828a1458a3451e2911480a3852629514d0a4852829614b8a74531fff14c8a6c53c29f14e0a805422a41510a8c54a2a71530aa85502ab1548ac855e2ac1588ab455c2b01598ad056a2ba15c0aec56e2b60d80ae45782c2fff8af457c2c115f8b005902c51620b0c58c2c71648b2859a2cb1678b4459c2ccfff8b4c5a02d616a0b485ae2de16a8b7c5b22da16c0b6c5c22dc16e8b885c02e41718b945ce2e61768ba05d42e91758bc05d82ef17706bfffffff1790bc45f62f317a0bd45ee2f817b0be45f42ff17e0c005fa2fe1808c086063051827fffffe3081830c1c6163091850c3061a30e1878c4862031118a8c5062c31818b8c7463231c18d0c4c63631e18f8c846403231910c983643241947ffc64a3271948cb865432c1968cac66032f1988cd866833219a8ccc66e33819e8ce8677fff19e0cf868233919f8d086863401a30d1068e3451a40d3069234e1a58d2869e3501a90d446a634d1ab0d646a83581ab8d546ba1b51adfffc6b435f1b00d706bc3621b08d8c6c83651b48d986d43711b58d9c6d036d1b60db86e9fff1b78dc06e43771ba8de06e63791bb0dec6fa37e1c08de86f83821c20e0c70a3871c30e2c7183891c40e2871a3971c78e387343910d58e4072dffffff8e487263981cc8e6c73e3a21ce8e7074839e1d18e8474c3a51d40e8074e3a91d57ffc757fff1d78ec47643ad1d80ed076c3b51d98edc77c3ba1dc0ee48463bb1de0ef484842221310a0854425214909c85c42d1df86dfffe42c21590d085e43021910c487043321a90d887243721e90ec87c43a21e110887e440220910c88a446fff912088e444224912889644e226114089a451229113c8a845322b11548ae45922d91688b046022e91708bc4612310f00366463fff919c8be46423311c48ca46823511a48de46b23711b48e046c23a11c88e647823b11dfffe47523c91ec8f447c23e91f8902482243120c90848724011fc910485244922891648d247124092248c249125091e49524b124c7821b8fff925c93849824f126893649d24f92649444a525012849464a6252129c9504aa25492b095bfff25592c495e4b225812cc9684ae25a92d896e4ba25c92ec97c4b826092fc97a4c026193109844c525e133c9904c6264933098e3c30db7ffc9944cb26693409a64d526893389a44d626b93609b24da26d93509b84e326e93789be4e1fff93809c44e427293989d64e727413a49d44ec27693bc9e44ee27813c49e64f427a93d89ee4fa27c13fc9fa4f927d93f89f85001e386e4a05fff2819414a02504284141ca1250b2831428a1a50e2879440a2250c28b9448a2a5162899460a28519fff9470a3451e28d9484a3a52428f9488a4a526290149ca5052329514a4a5652c29694b8a6053329914c4a5e53829a0f1837453929efffca6a53f29b14dca7453b2a01504a7c5432a114f0a885452a39518a905492a6152bffe54b2a69540a9c5552a8954caa45542ab153cab45582ab9564ab655c2ae9580abe55e2b09588ac65642b2959cacc56a2b495ac7901bc2b415b3ffe56d2b895c0ade5742ba95b8ae45782b995ecaec5772bc95f0af457d2bf15fcb025822c0160cb0a58dfff961cb085892c41630b0c58a2c7162cb1e5902c8965cb245932ca1664b2c5952cd9660b345a32ce967cb383ac0cd9680b3c5a22d27ffcb545a62d41684b4e5a92d716acb585b02d696ccb5e5b12d916d8b685b72da96e4b71fff2e096f0b745c22dd96f4b865c02df1714b8e5c62e49710b985c82e51738b9a5cb2e79740ba45d12eb98d4bb05d91e506efffe5db319977cc6c63731c98d0c7063f31d18f0c7a63b32018f8c826443219908c8a647324976bffe6463259928c9064c3269938ca0652327995cca665a3289950caa65632c996ccb065c3331980cc465e32e997ccc26632ee8f3437a667fff9994cd466433599a4cd866d33799a0ce466e33819cccea67133a19d8cf067733e19e4cf467b33efffccfc6803409a08d0a67f3419a10d106863439a28d1268b3461a34d2068e3489a48d1e69434b1a60d3469734a97507921c0fff9a64d2669c34d9a74d3c6a13519a80d3e6a43511a94d506a63549ab0d5c6a73591aa8d57fff3581ac4d5a6b335a1abcd6c6b535b9ae0d726ba35d9afcd786c035f1b08d8e6c135e9b10d8a6c93619b18d906cb3651b30bc03cc0df7ffcd9e6ce3691b44da66d03669b54da86d636b9b60dba6db36f1b64db46df36e1b8cdc06e13711b94dc9fff3739ba0dcc6e93771ba8dd66ec3769bbcde06f33789bc8de86f637a9be8dee6fd37f9be4e026f837d9bf8e005e11e58708bc46fc3817ffce087033829c18e0e7083849c2ce1e70a3869c38e187103889c50e2471338afffce2c5e338b9c60e3671938e1c68e4071d3909c78e3e7243911c98e4a7233941ca4e4e72b3969cb8e5472c3991cbce6273c2f30f4037ffff3999cc0e6a73439b9ce8e707393a09cece6c73d39f1cfce867403a11d10e8c7453a41d1fffe7493a51d38e9874b3a79d34ea07513aa1d48eac7533aa9d5ceb475c3ac9d60eb675e3ae9d84ebe7603b21d94ec47673b4177079c1c3fff9d8cecc7693b51db8ee076b3b61dbceda7713b91dd0eea77b3bb1de8ee67783be1de4eeffff3be9df8f027803bf9e0cf047843c29e18f0e7883c49e30f2078e3c69e2cf1478f3c91e50f227933cb1e60f2a79b3ce9e64bbc3cf0e29e70f347973cf7ffcf4079f3d11e84f467a53d21e98f4e7a93d41eb0f547ab3d69ebcf607ae3d89ecbffe7b43d99ed4f707b73dc9ee8f767bd3de1f00f847bf3df1f0cf887c53e31f1cf827c83e49f28f987cb3e69f38f9e5e41e88707ffe3d23e89f48fa67d53eb1f50fb47d73ec1f64fb87db3ef9f74fbc7e13f01f98fca7e93f18f5108dfff424211108a849425211d09884b427a1450a884d42721410a685542921590ae85842ca1690bc85b42e21750c27e22f28f5838c3c4430217fffe86343121910ca868433219d0d886943721c10d687143521b50de872439a1d87aa87843aa1efffe87943d21dd0e887d43e21fd0fc882440220510e883442221511488c443222111a88f44822251168923f2174c7841b14477ffd12289344aa25912889844ba26913289b44e227913a8a044fa28914a8a1458a2991468a4fffa29d1508aa454a2ad15a8ae457a2c91668b445622c116a8b745ca2e916c8bb45e22e117a8bf460230517c8c24629fb0bdc3d70e27ffd1865f1462231918e8c8464a3291968cc466a33d19c8d146923411ac8d346c23511ae8d92f87ffd1b48de46e23551be8db47023751c28e2471a3911ca8e6474239d1d68ea47623a51da8ee47823cd1e48ef47a23c4fd45e71e9873bffe8f747c23d51f88f647ca3ed1fa8fa47f23fd2009034822415202906481241d214908484a42d21890efffa44d21a910487a45122291548b244922e91848ca46923891b48fa47923a920491248524692449324952507e82f40f6038ffff493a4a525492c495a4b525c930497a4c5264935499a4d926893849ba4e527493c49f250527693d49fa511285fff4a2a5192809484a3a5252949504a1a53129694d4a7a5392a49554a8a5592b09534aba5512b295c3e816fc75c19d4ada583ffe9614aea57d2bc95a4b2258d2ca9664b4a5892ce96a4b5a5a12d896e4b6a5c92dffff4b8a5d12e09754b9a5d92f297a4bba5fd2f097b4bea5f93009814c125f13069854c326213169844c3a62531898a4c69fd4be43de0e6fffc39e98e4c7a644fd69944c826553269964cda65d3249994cd267133c9984cea67d3409a1fff87313487ed4d1a6a53449a54d6a69934e9ab4d426b13549af4d726c53649b34daa6c136c9b44dba6e13749b94de26f4fdc5f31ef87453809bb4df7ffd37e9c14e2270d3849c84e527193929cb4e2a73139a9ce4e8274539e9d94e9fffd3aa9d24eb27513ae9da4eda7713ba9df4f027793c69e54f227893cc9e74f427a93da9e94f7a7ad3d89f04f9a7b93e27f02fb0f843a49f24fd27e7ffe9fb4fe27f93faa004ffa805404a0352ca9694aea0552b29554b0a5b52ea971409fff530a9894bea6453029794c6a66532a99d4d0a6953529b14d6a6d53729c94dea70538a9cd4e8a7753aa9d94f4a063f897d07c61d0fffa9ed4f0a7953ea9fd504a8853f2a0150aa81541aa114f8a875452a2550ca8d545aa3151dfff5492a4d51ea90548aa5152ea9554c2a71536a9654eaa65534a9e550aa9153eaa35502a99544aa5554aa9d554aab5041fbcbde3e00ec7ffd558aae5542ac555aab0557aac93b0ab5559aad156cab755d2ae1572abb55f2af557eac0fffab0d578ac15612785588ac5563ab2558cacd5652b45596ac85662b3d5a0ad35672b495a8ad556b2b695b0ad756ca81cfe65f71f1074d5bbfff56e2b6d5c0ae256f2b8d5c2adf572aba15c8ae6573aba95d2aec5782bbd5d6af5576abbbffeaf65792bcd5eeaf8578abd15f2afa57dabf55feafc57f2c01602b035812c19608b07582ac21614b095862c354207f22fa8f903b9fff585ac4561cb0f5892c59626b1058a2c6162ab1a58cac7162eb1d58dac7d64ab22593ac85647fff58f2c8164cb245942ca5658b2b5952cc565ab2e599acc165eb3259a2cd566cb3759c2ce9672b3c59dacf967aa123fb17e07cc1d4fffacfd680b425a19fd1688b415a32d2168eb455a4ad29696b4c5a6ad3969eb515a82d4d6b3fff3fc2d596a8b575ac2d496aab5a5aead6d6bcb5c5b0ad816c6b5f5b12d916ccb6c5b2ada16ceb6b5b52dbd6d2b6d508a000bf23e50eb7ffc7ba7f75b92dc56e0b6e5b9add96e8b775baade16f6b795bd2df16feb7d5bf2e11702b831f41fffffeb805c12e1570cb875c42e29712b8b5c92e31722b8d5c7ae5d71cb995c9ae5172cb905caae61734b9d5cda8290045fb1f3875573cb9ffffae803b6ba15d12e8d738ba45d2ae9d74cba95d52ea1756bac5d6aec575cbb05d7fffc3aebb25d9aed176abb65dc2ee576ebba5de2ef5776bc55df2f0578cbbf5e12f01786bc85e22f2978ebc95e62f3d4268032fd0fb03c6801fffaf2d79abce5e8af497a0bd35eaaf517acbd75efaf657babe25ee2f817bcbe15f32f93ffe8045f1af957cebe85f5afb17d2bea5f82fb57dcbef5f8afd17e6bf25faafd98d0c665fc319d8d6c6a634b1b17f4a1440298047d41d9fffb1b98dac6f63831c58e8c72639afdd8eac7963d31d98f0c7b63bb1f58f8c7f63f3201902bf9fffb211904c83643321590ec88644b22991cc8b646b24991ec8c648b241928c9664ab25d932c9864d326d938bfb50aa018bfc3f50f27ffcbf8bfc5ff3279944ca364fb24d940ca164eb29194cca5653b2ad950cac657b2b5952caefffaff5964cb02eab2c57b4cb365532d996acb765a32e1974cbb65cb2f597ecbc66132f998ecc36603311982cc95ffa85900e5ff1f4876bffea17662b319990ccd66633299a0ccb667b3399b4cd1669b3519aacd266c33659b6cdc66b7ffd430cd766eb37d9bcce0670b3899c6ce867233999cece9672b3b59d6cec67533b99decf0678b3c99e6cf467eb0014128082fe8fc83bbfff67ab009806cf767b33e59f6cf867d33f99fecfc6803405a04d04684b40da0cd07682b42d808d08687342bffed0d5edb431a24d0f688b441a28d1568b3465a26d1768db461a34d1c68eb479a40d2368fb4898029f43f3975878a1b4603a027ffec0b690b491a4cd25693b4a1a54d2969634b9a56d30696b4bda66d3169934d1a6ffff406b031a6ac0569b34e5a74d3869e34eda7ad3f6a234f9a8cd406a1350da82d476a2b525a98d4b6a7b521a9ac0d50ca028c063eb0effffda9cd516a53551aa4d566abb54daa0d586aab569abcd596ae357dab6d606b0b575ac6d62fffb5a5ac8d656b3b599ad4d6b6b435b5adcd6f6b635c1aecd726b8b5cdae8d756bbb5e1af2d7a6c035edaf8d81605286d0166051f68784c0ca1a6bffffdb06d846c1361dafad7e6c43615b12d866c63629b16d8d6c9b639b1ed906c8981fffed9e6ca287db2cd926cab661b2ed9b6cd3665b38da06ceb685b3eda26d1b69db4ada66d43691b54dab6d4b03d43c80c3050fe43d1fff0f48fb9824dad60336b1b5cdb06da36c9b6adaf6d9b6d9b70db16ddb6e9b72db76df36ffffe1e51f83085820dbc6deb701b86dc46e0b709b90dc66e2b71db92dca6e7b735b96dd16e63739ba0dd46ec375d81ca1c40798207ec1e65103759bb2ddafffb76dbbcddd6ee377dbc6de06f13785bc8de56f3379dbd6ded6f7b7a9be4a256f77ffdbd8df36fa37c1be2df66fbb7d5bf2dfa6ffb7edbf0dfc702b821c08e06703b829c12e0e706b82dc1ec1550ea038c003ef0ef27d5c21fff510b831c24e1173c39ddcfae7a73cb9edcfce8073fba05d04e8373e3a1dd0ae84709a88fffee8a4fb3855d0ce88744ba2dd1ce8c747ba41d22e92749ba59d28e9574dba61d44e9774d3a71d3ae1d608a8890206021f88781d32e1bfffba79d46e9f750ba81d50ea57533aa9d4eeb1754bad1d56ead7563abdd5ceb67587ffdc3ceb37593addd74eb575c3ae5d7aebc75f3b19d8eec075fbb0dd82ec27643b11d8aeca764bb2dda6ecf70e30654488113048fdc3cea2afffb091826ecc7673b35bfced076a3b55da2ed676bbb61db2eda76ebb79db6ee076e3b7fffea276113061dc4e20771bb85dcaee67743bb5dd4ee4773bbadddeeec7783bc5ddcef47793bf9de6ef777ab87d846a2840a182c7e81ea40b3889c4bfff77b3be1df2efa77ebbeddf8eff7813c05e06f067823c1de18f05785bc21e12e21fffa049e14e14787bc35e1cf10788bc49e28f16789bc61e2af1a78cbc6de40f1d78e3c79e3ef217913c9dc4cc1a515a04cc1e3f80f6fffd84ac26791bc91e4af26711bca1e52f2a796bcade5ef2c7983cc5e64f3379abcd1e70f39fffb09d850e2479b3cdde74f3c79dbcf9e7af3f7a03d19e88f417a13d1de86f4c7a43d25e94f4e7a5bd3de9ae27615a8b502e61d1fd07efffe37f6e9b755ea0f517a93d55ea8f5e7ac3d65ea6f5b7b03d59eaef5a7aebd7dec2f627b1fffdc6ae377b2bd91eccf671c03db1ed2f6a7b83da1edaf6b7b7bdb9ee4f717ba3dd5ef0f777bdbdd9ef8f7e71930a545c8193060fec3d7fff71a38e9c52e367bd3dfdefaf797c03e05f04f877c1be15f12f847c33e21f18f8b7c6be3bffee3371db8adf2adfd7c93e3df22f947c9be5df2cf907cc3e69f32fa37d23e6df38f9d7d43e99f3cfa57d4b8e585aa2941698707fc1fa6157ffdf56c2e7d13e9df54fad7d63eb9f5efb17d9bec1f64fb57db3ef1f76fb97da3ef9f81fff6163eddf74c087dfbef5f82fc27e23f0df8afc67e3bf21f94fcc7e73f2df92fcd7e93f41fa2fd57ea3f4dc92c3e51fa06cc3c40b0fe7ffdc70fd67ebb859fb2fde7edbf61860fe07ee3f75fd0fda7efbf91fc2fe37f4bf9dfd6fea619fffdfd8fed70c38f1fdcff17f7bfc1fe6ff57f93fd1ffcff7845c226114fff844423212308d8484282002e3f61928b103460e1fe87b0ff3fff604b051c2f08f849423a12b09384a425a1350a284fc25e143098851c2961490a6856b1410310a7fffb0e21510ac70cc2aa1530ab85b42c615f0ae85d42de1770b885cc2f218b29985ec2fa17f00071830594167fa2f60f6c395fff700401a182c34801430e0070c2860431218d0cd86743221a10cf868c34a1a70d494d4ad3ffec3980240321b2e0186b40261ab0d786d43621b90dd872c36e1cf0df8724b7e58f2b094e439a53b0ed80db905878a31418187c81c1fdfffb8f602d01d82343a21d30ea875c3b21df0f087743c61e90f287dc3fa1e70fc87b44061fb015fffb90e02f10287fbfda207104880441620f106884443621310a885c45a229112958c44e22b2b288cc069c96c3d517a070c203fc0f738a2236e2afffb8b222f11888e4476235120890c4a65712b5959c47a5912ca9664b265a12f571f390a25ffff89144aa23edd2895c4b659712e89944b22672e295ccb3a5bd2e0967cade53d2e1991c4c6030e2d60ba830ff65ea1ec8723ffef9f7fc20ba26101989a44d626f13689dc4e22731418a5450a28b1448a0451a28f1438c2fffd03b01e8a4452e29301c8a6453629cfa08c345be2b115189d448e2190f586f431e161099972cbda33b01f725313d47c82f31010303fdfff72230edff31248a9456629f15a8abc5722b715d8afc5822bd1618b145922c71688b4c5bbffec3a722c5962cd17081045ca2e31738ba45de2ed1678aac4fa24f11087cc38a1970b484ecaea649178810b9318a2a41419988881a2008bac08fffe40f73145ea2f717c8bec5e63111898c5c63e3151878c64a863432a094dca8a549fff726c54204b18d8c70e562fd1968c8467a36919f8c8cbe65a33268db4a7e5c72cd95b46729552e48e6c091cc0c5452120c8c424100ffb07583ffff7f297a63250288b6468204f1a28d2469a3472e797c4b9a5f51a997e530e5ef4c16291835881fff82246a201102d8d3c6e634b1aa951c6ba64f2d2a6c4aee5ab2eca6d4ba69594c297f472e058e2e60da834ff85eb1ed0727ffe81e51939423272a78d6465232b0228dbc65e5fb2fb8cd46d660730da6e4afa95d4aba6ca913fff0303fec6e1cc31ad8ddc6ea3671bc952c6fa5792d398054d261930e974536e9894ada83cca237b04772730fd46682130890003dec316217ffdff71808bfc0163071ca805473e5ff3019894c4261f314988d422a13536a9ad4198a7fff61ac0be05d2bf803c6fe3991e18e74aa25ad304989cc96655317a85cbb69bb4c5a57d4e66531d0819b93d886a3441018487fe1f0fffc0388031d37f14c6a54ce408e8c6ae6571b199f4cee675315996548aa15520a8fd47aa3a411fffb98e0651e482547ee42533d8eb4d0a7333549d8558a6d75379ef54367054dfa6452c6a433c7914c0c5ca8c415182088c264020f8c10e09b0488e9470265d1d78ecc757fff32d8ea4c6e67933f9a94d46a77565abe54e2ac9579fffc0d23c50368f4402e3f51f895ecb5262d3029984c62ac7341a9ed49aa1f2eaa70d32a96757a9a9c76a096e6462c290d06c62520a080fffee02732c7aa3c73329ac484665f1fd9accda26d95549b4d4926d54c6aa7d53aa9b54caa5fffe3cb1ff717c799c073408f3cd0e6ab36d9abceceaf75669c2d4eaa4750c9b7537a98f4b0aa8ce723f3049734315d480831312104c404a47fffc83e6ad1eb9b84e0242138390a4e066ff386ab3ce1eaa557faa85652afb57eac8d643fff1f1915283a3f921398ccd7273536f9e44ec6711581ab4554ea79525a8750929c14c9a5956567bf24182f399d8aaa4541a188c8242018ec3ff2403fff6f447b6405200975cd126b535b9afd5a6ad5580ac9560ab575aaacb56a2b4f1c2729c7be0b51ec9cc7ffe4072159d7ce2a78d597ac255aeaad53fa9454468454e3a6652d6b593dd9023fe9bd2bd84e39ed8b4a3940c1fffd046c2f813476e42d0359a3cd166bb35ea7d4e129f14f7a7b53d69e94f3a7953c69e14effffa07d86d0378264d823d31fe9cbceba78b5a9ac9d60ead9555a9f549ea21421a71532e9694f99ee489a0bae6662b292506a62720b0815cad0399b9ce27fff3319a341166931dc9e5566ab5b5b2ad7d716b895c3ae15706b815bfadf39a7fff396828c8f601b38c9b94eb67893dbad75666b0b56daabd502a53512a7dd39299b4b6ae3508244f05b728b11146e82430a90103e7fff8f8307146b21a902c8226ef3489bacdd27713b79b8ced67693f89d94fda7eb3f49f9cfc948dfff903b07a38742691448fa7c53cb9db4e767173769b14d2e66931d9834bbe5b12c195556ce7f3218830394988aa38413185880a1f4fffc711cab04f8e2c85e3dd1f28e0c87243721f90cc88645722d916490a4b125791fc9564a9fff72d414248123590f48263ef1df8e4c6ca3371848b6c55a27f128888c3ea1c70cc85ac27ab373cc92b4171cd4c5952420dcc4c4151027ffe09d3cd9e4c8827733cf72bcf4279d56eafbd6c6b615f4ae557cabe35f0af7d7babdb5ecfffb96673705f921ce3a7a33e09dd4fdeb915b4aced61aadf558aa0d4aaa274fca72d33a96f5f8a12c9660a4e6b62da92907062820b881a023fff814c18e40d3799074e4273d3e19f1cf92827412a08d04281f40ea06d03281740aa04c03ffff05491240aa84f2319fdcf967a73bc9cfce466f53639a64cd663d3079784b665852abaf9d05a4b506272c311d46c82530a100c3e4c5a9194897fff3a09d3c8ba74b3a49d1ce8a7433bba14cefe8ab454a29d14a8a3450a27d13bffec46923496e43b423a0acff27cd3d59df4ea672537b9b24d3666d31f9844bc65b52c395657d68af22f81d39b58b8a4b41d18a483020741cfffe0af03b8e4482a7af38d9d4571ebf35c9b06d832b3160ab04d822c0f606b02d812c07fff413c04e0c3233a00d0be4895fba0c5736b6d59fac455c6ab5543a9654569fd4e7a6852e6c1f45d92ec159cdec5e526a0f0c5641a104fffe48b3fd9ff49268073faaf24f9eb975e1af0577ebbd5ddaee576ebb55d9aec575ebad5d592e4f5a7d1fff9184ffe83760bafd50a2b995b5acf561eae1559aa154aea294fda73533e9715e2a2b491e078e31610283cffc5ed1ee072e3c11f68327ffe3e723b91b498e4c5261930497e4bd274939c9ca4e3270937c9ba4db26c935c0fffff26592648e644520b8fa477638d1af8cc46062d515389e449621d0f7870432616509bb094faa4f506972e312147482930c101c3edfff625c04241b24aa005016c53611b08589ac1d624b11d88ac43620b0fd87ac3b61cb0dd86bffec4983348de4eb458a16584ebed5e5ae756deb39589ab9556ea8952da8b53fe9d14d1a5d58a280924b80939b18c2a5041f98b883a20cfffc0f682942a9f6506abf9640b12d8fac7b63cb1dd8eac73638b1bd8dac6b634b19d8cac63fff9e04fba07141ca2d589ec295fdaf3573eb715a0ac555ceab9545a97545ea014e9a6952eec8542d93bc19dce6c62528a100c5e41e106fffd3eee1aa19d0ca863234a234f4a889443a21510688143fa1f50f687943ba1d50e6871437fffc921c8d45b4fc50ba82f4029f4cf5277b3a69c7cde26c334a999cc7260b2ee96bcb025535e3a22c9e20cae6e62ea93107662a20c8823fff05882042120a706883542020ff07e83ec1f20f707a83cc1e20ef07683ac1d20e7072838fffe0d705582140ae028ffd7f33f3df70fa17c53dcdeb8f457973c5de00ee97693aedd48e8dad0d12249b081738317d49c83d316106c415fff723c9928f13eda3b4fae8e9473a3951c68e146fa3751b68d946ba3551a68d1467a335195ce5276fffd16689542ba0ed01a7df3d89e0ceaa72737c9b2cd3a66f320984cbca5b72c4956d8aa8ef26a82cb92186ea2640a98107e61e2927c93bfff26793349a64f72919484a3e51d28d9464a2e5152899444a1e50d2859424a0e505fff93cc9a24a323a911c8323eb1de8e3c6c23331828b5c55227b126887c3e21c30ca859c272c7f45c949c209ce2c60527a0f8c5a41c105fffe89745fa30d182c57686b42da12d07682b40da02cff67eb3ed9f2cf767ab3cd9e2cef676fffd0c28eb419a23d906c5d617b0057a6ba55bbad25636aed55faa454c6a35503a76535697d68aa2f4a4a10ae74631a94908263020f883a4a7fffb39c94207d670b37d9bacdb66cb35d9aacd3668b33d99accb664b31d98acc3660b2fca57fff689820c94ac8962db0b57febd15d1add568eb19575aaf551ea61519a8153ae9a94bdb39518a4fd06d72f313547882b30d10243f1083fffdae2d6f294b43dad2d676b2b58dac2d5f6aeb56dab2d576aab54daa2d4f6a6b52da93fff06fb45d9d24f9646b17d862c035eaae9d6f2b4b58eabbd582a93532a8dd4129db4d6a5fdad68f329684339d58c8a5342118c484020ffffca0286948fa24d23691948ba455226911487a435216909483a41520690147fa3f51f68f9297fffd1ea8c744ca1ad07a80f3f09eccf0a7573949becd9a69f338990cc2a5e72dc962cabac8b49093fc1b9cbac4c51da0a8c324080fbfffe9514a7a5352969494a3a51528694149fa4f527693949ba4d5266931497a4b5256929493fffd2468f7464a26d0da83f4089f8cf6a7873ac9cacdfa6cf35099ccc8a6172f496ecb1a55f6b9a54ca6210ee76632a951086632210884247965db2e596ffff659b2c595ecad655b2a594eca5651b28593ec9d64db26592ec95649b245adbfff688b38c8e2c8762cb0ad7fabcf5d0adcd68ab17574aaed51aa5f518a80d3aa9a74bcb2d523a4fb06c72db12947282830b90183ebfffb515a86d4169fb4f5a76d3969bb4d5a66d31697b4b5a56d29693b495a46d2168fb475a36d75fffb4659d6cbd647b185866c055ebaea56f6b4d58fabc5586a95533a8e54169dd4d7a605a8e925281838397d89ca3d416186c8141f9
open Friedland.Binary.PivotSteps
def mask := geometric 5819 6042
def z0 : State := (groupRows 5819 57 (row 11 23 23 P) 106 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5819 mask 21 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5819 mask 21 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5819 mask 21 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5819 mask 21 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5819 mask 21 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5819 mask 21 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5819 mask 21 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5819 mask 21 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5819 mask 21 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5819 mask 21 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5819 mask 21 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5819 mask 21 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5819 mask 21 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5819 mask 21 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5819 mask 21 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5819 mask 21 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5819 mask 21 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5819 mask 21 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5819 mask 21 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5819 mask 21 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5819 mask 21 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5819 mask 21 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5819 mask 22 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5819 mask 22 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5819 mask 22 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5819 mask 22 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5819 mask 22 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5819 mask 22 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5819 mask 22 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5819 mask 22 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5819 mask 22 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5819 mask 22 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5819 mask 22 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5819 mask 22 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5819 mask 22 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5819 mask 22 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5819 mask 22 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5819 mask 22 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5819 mask 22 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5819 mask 22 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5819 mask 22 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5819 mask 22 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5819 mask 22 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5819 mask 22 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5819 mask 23 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5819 mask 23 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5819 mask 23 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5819 mask 23 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5819 mask 23 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5819 mask 23 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5819 mask 23 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5819 mask 23 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5819 mask 23 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5819 mask 23 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5819 mask 23 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5819 mask 23 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5819 mask 23 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5819 mask 23 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5819 mask 23 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5819 mask 23 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5819 mask 23 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5819 mask 23 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5819 mask 23 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5819 mask 23 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5819 mask 23 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5819 mask 23 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5819 mask 24 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5819 mask 24 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5819 mask 24 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5819 mask 24 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5819 mask 24 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5819 mask 24 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5819 mask 24 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5819 mask 24 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5819 mask 24 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5819 mask 24 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5819 mask 24 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5819 mask 24 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5819 mask 24 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5819 mask 24 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5819 mask 24 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5819 mask 24 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5819 mask 24 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5819 mask 24 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 5819 mask 25 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 5819 mask 25 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 5819 mask 25 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 5819 mask 25 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 5819 mask 25 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 5819 mask 25 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 5819 mask 25 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 5819 mask 25 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 5819 mask 25 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 5819 mask 25 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 5819 mask 25 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 5819 mask 25 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 5819 mask 25 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 5819 mask 25 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 5819 mask 26 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 5819 mask 26 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 5819 mask 26 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 5819 mask 26 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 5819 mask 26 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 5819 mask 26 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 5819 mask 26 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 5819 mask 26 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 5819 mask 26 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 5819 mask 26 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 5819 mask 26 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 5819 mask 26 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 5819 mask 26 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 5819 mask 26 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 5819 mask 27 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 5819 mask 27 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 5819 mask 27 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 5819 mask 27 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 5819 mask 27 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 5819 mask 27 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 5819 mask 27 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 5819 mask 27 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 5819 mask 27 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 5819 mask 27 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 5819 mask 27 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 5819 mask 27 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 5819 mask 27 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 5819 mask 27 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 5819 mask 28 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 5819 mask 28 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 5819 mask 28 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 5819 mask 28 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 5819 mask 28 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 5819 mask 28 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 5819 mask 28 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 5819 mask 28 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 5819 mask 28 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 5819 mask 28 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 5819 mask 29 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 5819 mask 29 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 5819 mask 29 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 5819 mask 29 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 5819 mask 29 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 5819 mask 29 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 5819 mask 29 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 5819 mask 29 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 5819 mask 29 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 5819 mask 29 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 5819 mask 30 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 5819 mask 30 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 5819 mask 30 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 5819 mask 30 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 5819 mask 30 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 5819 mask 30 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 5819 mask 30 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 5819 mask 30 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 5819 mask 30 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 5819 mask 30 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 5819 mask 31 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 5819 mask 31 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 5819 mask 31 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 5819 mask 31 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 5819 mask 31 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 5819 mask 31 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 5819 mask 31 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 5819 mask 31 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 5819 mask 32 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 5819 mask 32 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 5819 mask 32 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 5819 mask 32 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 5819 mask 32 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 5819 mask 32 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 5819 mask 32 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 5819 mask 32 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 5819 mask 33 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 5819 mask 33 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 5819 mask 33 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 5819 mask 33 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 5819 mask 33 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 5819 mask 33 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 5819 mask 34 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 5819 mask 34 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 5819 mask 34 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 5819 mask 34 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 5819 mask 34 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 5819 mask 34 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 5819 mask 34 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 5819 mask 34 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 5819 mask 35 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 5819 mask 35 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 5819 mask 35 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 5819 mask 35 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 5819 mask 35 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 5819 mask 35 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 5819 mask 36 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 5819 mask 36 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 5819 mask 36 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 5819 mask 36 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 5819 mask 37 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 5819 mask 37 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 5819 mask 37 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 5819 mask 37 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 5819 mask 37 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 5819 mask 37 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 5819 mask 38 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 5819 mask 38 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 5819 mask 38 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 5819 mask 38 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 5819 mask 39 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 5819 mask 39 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 5819 mask 39 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 5819 mask 39 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 5819 mask 40 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 5819 mask 40 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 5819 mask 40 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 5819 mask 40 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 5819 mask 41 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 5819 mask 41 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 5819 mask 41 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 5819 mask 41 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 5819 mask 42 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 5819 mask 42 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 5819 mask 42 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 5819 mask 42 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 5819 mask 43 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 5819 mask 43 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 5819 mask 44 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 5819 mask 44 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 5819 mask 44 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 5819 mask 44 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 5819 mask 45 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 5819 mask 45 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 5819 mask 46 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 5819 mask 46 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 5819 mask 47 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 5819 mask 47 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 5819 mask 47 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 5819 mask 47 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 5819 mask 48 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 5819 mask 48 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 5819 mask 49 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 5819 mask 49 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 5819 mask 50 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 5819 mask 50 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 5819 mask 51 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 5819 mask 51 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 5819 mask 52 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 5819 mask 52 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 5819 mask 53 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 5819 mask 53 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 5819 mask 55 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 5819 mask 55 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 5819 mask 56 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 5819 mask 56 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 5819 mask 57 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 5819 mask 57 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 5819 mask 59 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 5819 mask 59 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 5819 mask 61 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 5819 mask 61 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 5819 mask 62 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 5819 mask 62 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 5819 mask 64 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 5819 mask 64 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 5819 mask 67 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 5819 mask 67 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 5819 mask 69 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 5819 mask 69 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 5819 mask 72 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 5819 mask 72 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 5819 mask 75 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 5819 mask 75 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 5819 mask 78 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 5819 mask 78 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 5819 mask 82 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 5819 mask 82 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 5819 mask 87 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 5819 mask 87 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 5819 mask 92 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 5819 mask 92 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 5819 mask 99 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 5819 mask 99 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 5819 mask 107 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 5819 mask 107 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 5819 mask 118 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 5819 mask 118 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 5819 mask 133 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 5819 mask 133 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 5819 mask 154 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 5819 mask 154 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 5819 mask 189 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 5819 mask 189 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 5819 mask 263 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 5819 mask 263 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 5819 mask 222 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 5819 mask 222 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5819 mask 1 z147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 23 23 106 P 6039 ops=true :=
  PivotSteps.verify_of_pass 11 23 23 106 P 6039 ops (by decide) (by decide)
    (PivotSteps.append 5819 mask 21 6018 z0 z1 step0 (PivotSteps.append 5819 mask 21 5997 z1 z2 step1 (PivotSteps.append 5819 mask 21 5976 z2 z3 step2 (PivotSteps.append 5819 mask 21 5955 z3 z4 step3 (PivotSteps.append 5819 mask 21 5934 z4 z5 step4 (PivotSteps.append 5819 mask 21 5913 z5 z6 step5 (PivotSteps.append 5819 mask 21 5892 z6 z7 step6 (PivotSteps.append 5819 mask 21 5871 z7 z8 step7 (PivotSteps.append 5819 mask 21 5850 z8 z9 step8 (PivotSteps.append 5819 mask 21 5829 z9 z10 step9 (PivotSteps.append 5819 mask 21 5808 z10 z11 step10 (PivotSteps.append 5819 mask 22 5786 z11 z12 step11 (PivotSteps.append 5819 mask 22 5764 z12 z13 step12 (PivotSteps.append 5819 mask 22 5742 z13 z14 step13 (PivotSteps.append 5819 mask 22 5720 z14 z15 step14 (PivotSteps.append 5819 mask 22 5698 z15 z16 step15 (PivotSteps.append 5819 mask 22 5676 z16 z17 step16 (PivotSteps.append 5819 mask 22 5654 z17 z18 step17 (PivotSteps.append 5819 mask 22 5632 z18 z19 step18 (PivotSteps.append 5819 mask 22 5610 z19 z20 step19 (PivotSteps.append 5819 mask 22 5588 z20 z21 step20 (PivotSteps.append 5819 mask 22 5566 z21 z22 step21 (PivotSteps.append 5819 mask 23 5543 z22 z23 step22 (PivotSteps.append 5819 mask 23 5520 z23 z24 step23 (PivotSteps.append 5819 mask 23 5497 z24 z25 step24 (PivotSteps.append 5819 mask 23 5474 z25 z26 step25 (PivotSteps.append 5819 mask 23 5451 z26 z27 step26 (PivotSteps.append 5819 mask 23 5428 z27 z28 step27 (PivotSteps.append 5819 mask 23 5405 z28 z29 step28 (PivotSteps.append 5819 mask 23 5382 z29 z30 step29 (PivotSteps.append 5819 mask 23 5359 z30 z31 step30 (PivotSteps.append 5819 mask 23 5336 z31 z32 step31 (PivotSteps.append 5819 mask 23 5313 z32 z33 step32 (PivotSteps.append 5819 mask 24 5289 z33 z34 step33 (PivotSteps.append 5819 mask 24 5265 z34 z35 step34 (PivotSteps.append 5819 mask 24 5241 z35 z36 step35 (PivotSteps.append 5819 mask 24 5217 z36 z37 step36 (PivotSteps.append 5819 mask 24 5193 z37 z38 step37 (PivotSteps.append 5819 mask 24 5169 z38 z39 step38 (PivotSteps.append 5819 mask 24 5145 z39 z40 step39 (PivotSteps.append 5819 mask 24 5121 z40 z41 step40 (PivotSteps.append 5819 mask 24 5097 z41 z42 step41 (PivotSteps.append 5819 mask 25 5072 z42 z43 step42 (PivotSteps.append 5819 mask 25 5047 z43 z44 step43 (PivotSteps.append 5819 mask 25 5022 z44 z45 step44 (PivotSteps.append 5819 mask 25 4997 z45 z46 step45 (PivotSteps.append 5819 mask 25 4972 z46 z47 step46 (PivotSteps.append 5819 mask 25 4947 z47 z48 step47 (PivotSteps.append 5819 mask 25 4922 z48 z49 step48 (PivotSteps.append 5819 mask 26 4896 z49 z50 step49 (PivotSteps.append 5819 mask 26 4870 z50 z51 step50 (PivotSteps.append 5819 mask 26 4844 z51 z52 step51 (PivotSteps.append 5819 mask 26 4818 z52 z53 step52 (PivotSteps.append 5819 mask 26 4792 z53 z54 step53 (PivotSteps.append 5819 mask 26 4766 z54 z55 step54 (PivotSteps.append 5819 mask 26 4740 z55 z56 step55 (PivotSteps.append 5819 mask 27 4713 z56 z57 step56 (PivotSteps.append 5819 mask 27 4686 z57 z58 step57 (PivotSteps.append 5819 mask 27 4659 z58 z59 step58 (PivotSteps.append 5819 mask 27 4632 z59 z60 step59 (PivotSteps.append 5819 mask 27 4605 z60 z61 step60 (PivotSteps.append 5819 mask 27 4578 z61 z62 step61 (PivotSteps.append 5819 mask 27 4551 z62 z63 step62 (PivotSteps.append 5819 mask 28 4523 z63 z64 step63 (PivotSteps.append 5819 mask 28 4495 z64 z65 step64 (PivotSteps.append 5819 mask 28 4467 z65 z66 step65 (PivotSteps.append 5819 mask 28 4439 z66 z67 step66 (PivotSteps.append 5819 mask 28 4411 z67 z68 step67 (PivotSteps.append 5819 mask 29 4382 z68 z69 step68 (PivotSteps.append 5819 mask 29 4353 z69 z70 step69 (PivotSteps.append 5819 mask 29 4324 z70 z71 step70 (PivotSteps.append 5819 mask 29 4295 z71 z72 step71 (PivotSteps.append 5819 mask 29 4266 z72 z73 step72 (PivotSteps.append 5819 mask 30 4236 z73 z74 step73 (PivotSteps.append 5819 mask 30 4206 z74 z75 step74 (PivotSteps.append 5819 mask 30 4176 z75 z76 step75 (PivotSteps.append 5819 mask 30 4146 z76 z77 step76 (PivotSteps.append 5819 mask 30 4116 z77 z78 step77 (PivotSteps.append 5819 mask 31 4085 z78 z79 step78 (PivotSteps.append 5819 mask 31 4054 z79 z80 step79 (PivotSteps.append 5819 mask 31 4023 z80 z81 step80 (PivotSteps.append 5819 mask 31 3992 z81 z82 step81 (PivotSteps.append 5819 mask 32 3960 z82 z83 step82 (PivotSteps.append 5819 mask 32 3928 z83 z84 step83 (PivotSteps.append 5819 mask 32 3896 z84 z85 step84 (PivotSteps.append 5819 mask 32 3864 z85 z86 step85 (PivotSteps.append 5819 mask 33 3831 z86 z87 step86 (PivotSteps.append 5819 mask 33 3798 z87 z88 step87 (PivotSteps.append 5819 mask 33 3765 z88 z89 step88 (PivotSteps.append 5819 mask 34 3731 z89 z90 step89 (PivotSteps.append 5819 mask 34 3697 z90 z91 step90 (PivotSteps.append 5819 mask 34 3663 z91 z92 step91 (PivotSteps.append 5819 mask 34 3629 z92 z93 step92 (PivotSteps.append 5819 mask 35 3594 z93 z94 step93 (PivotSteps.append 5819 mask 35 3559 z94 z95 step94 (PivotSteps.append 5819 mask 35 3524 z95 z96 step95 (PivotSteps.append 5819 mask 36 3488 z96 z97 step96 (PivotSteps.append 5819 mask 36 3452 z97 z98 step97 (PivotSteps.append 5819 mask 37 3415 z98 z99 step98 (PivotSteps.append 5819 mask 37 3378 z99 z100 step99 (PivotSteps.append 5819 mask 37 3341 z100 z101 step100 (PivotSteps.append 5819 mask 38 3303 z101 z102 step101 (PivotSteps.append 5819 mask 38 3265 z102 z103 step102 (PivotSteps.append 5819 mask 39 3226 z103 z104 step103 (PivotSteps.append 5819 mask 39 3187 z104 z105 step104 (PivotSteps.append 5819 mask 40 3147 z105 z106 step105 (PivotSteps.append 5819 mask 40 3107 z106 z107 step106 (PivotSteps.append 5819 mask 41 3066 z107 z108 step107 (PivotSteps.append 5819 mask 41 3025 z108 z109 step108 (PivotSteps.append 5819 mask 42 2983 z109 z110 step109 (PivotSteps.append 5819 mask 42 2941 z110 z111 step110 (PivotSteps.append 5819 mask 43 2898 z111 z112 step111 (PivotSteps.append 5819 mask 44 2854 z112 z113 step112 (PivotSteps.append 5819 mask 44 2810 z113 z114 step113 (PivotSteps.append 5819 mask 45 2765 z114 z115 step114 (PivotSteps.append 5819 mask 46 2719 z115 z116 step115 (PivotSteps.append 5819 mask 47 2672 z116 z117 step116 (PivotSteps.append 5819 mask 47 2625 z117 z118 step117 (PivotSteps.append 5819 mask 48 2577 z118 z119 step118 (PivotSteps.append 5819 mask 49 2528 z119 z120 step119 (PivotSteps.append 5819 mask 50 2478 z120 z121 step120 (PivotSteps.append 5819 mask 51 2427 z121 z122 step121 (PivotSteps.append 5819 mask 52 2375 z122 z123 step122 (PivotSteps.append 5819 mask 53 2322 z123 z124 step123 (PivotSteps.append 5819 mask 55 2267 z124 z125 step124 (PivotSteps.append 5819 mask 56 2211 z125 z126 step125 (PivotSteps.append 5819 mask 57 2154 z126 z127 step126 (PivotSteps.append 5819 mask 59 2095 z127 z128 step127 (PivotSteps.append 5819 mask 61 2034 z128 z129 step128 (PivotSteps.append 5819 mask 62 1972 z129 z130 step129 (PivotSteps.append 5819 mask 64 1908 z130 z131 step130 (PivotSteps.append 5819 mask 67 1841 z131 z132 step131 (PivotSteps.append 5819 mask 69 1772 z132 z133 step132 (PivotSteps.append 5819 mask 72 1700 z133 z134 step133 (PivotSteps.append 5819 mask 75 1625 z134 z135 step134 (PivotSteps.append 5819 mask 78 1547 z135 z136 step135 (PivotSteps.append 5819 mask 82 1465 z136 z137 step136 (PivotSteps.append 5819 mask 87 1378 z137 z138 step137 (PivotSteps.append 5819 mask 92 1286 z138 z139 step138 (PivotSteps.append 5819 mask 99 1187 z139 z140 step139 (PivotSteps.append 5819 mask 107 1080 z140 z141 step140 (PivotSteps.append 5819 mask 118 962 z141 z142 step141 (PivotSteps.append 5819 mask 133 829 z142 z143 step142 (PivotSteps.append 5819 mask 154 675 z143 z144 step143 (PivotSteps.append 5819 mask 189 486 z144 z145 step144 (PivotSteps.append 5819 mask 263 223 z145 z146 step145 (PivotSteps.append 5819 mask 222 1 z146 z147 step146 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5819

namespace Friedland.Binary.Ex5760
def P : Array Point := #[(138,9549657,14217579),(822,12814012,1058757),(262,1978348,8312022),(780,7541209,7922961),(668,6368887,13232583),(215,1574703,8184877),(30,14987373,14021812),(400,7260627,10191119),(781,12870770,35334),(713,7472358,4468286),(739,13452415,3837994),(606,15859011,1715088),(924,5325586,513215),(23,426911,10897576),(555,154434,15756309),(903,6395546,11517288),(222,16257805,7081941),(744,487224,8852153),(228,12812777,7346535),(962,8318350,9275445),(239,5799891,3873298),(694,3670537,12766585),(471,15976011,4861729),(949,360538,6982341),(858,15372457,9335755),(945,10775912,1677727),(191,10558790,16652116),(742,14427509,4972606),(124,12467933,5581699),(918,12104500,16328464),(729,8402025,15710866),(991,7081781,8518082),(850,15270372,11245862),(195,5089680,4767404),(602,16331805,14805541),(512,14196837,15785909),(518,6599379,9881819),(874,579248,8056872),(249,12477730,13378224),(414,6951036,11152546),(178,6159316,9207316),(904,11795067,13016396),(691,12385201,6286474),(89,7364555,11136009),(521,1810787,13060100),(168,8739897,14092049),(403,6216339,8215694),(751,496186,7873886),(45,5176265,11800794),(869,16495153,10314813),(608,9700183,6603507),(663,2857986,2828543),(515,3807377,16476512),(13,12927234,3347330),(553,15436489,14433268),(562,3895270,6785627),(527,5768442,15979752),(868,9693789,5926957),(471,15263157,4517760),(676,9193853,10216399),(981,12237305,95784),(393,13147554,14377221),(841,16016308,14867627),(961,12423586,8598323),(829,2168446,8701978),(797,9418023,3447471),(437,15933646,941593),(493,14596349,6119256),(584,9301309,3352750),(964,8467805,6935702),(497,13645774,5985943),(425,5806225,26588),(552,9061535,10460418),(806,10275248,5555565),(470,10063901,469343),(824,3852134,10659759),(182,9240157,9805627),(186,14445332,1536817),(818,9244735,13373078),(872,13697547,15618750),(262,544574,14122135),(967,11292972,1182014),(86,14563934,280023),(464,244276,12652459),(774,4717698,4186910),(276,1836915,13376269),(640,3097245,5778457),(298,1166275,2809686),(164,4281816,8847975),(975,2821005,11016869),(280,10875039,11938498),(302,7628628,11788101),(330,8329782,7948559),(117,396523,5234575),(396,5760331,7061844),(816,3154777,4335583),(112,4252323,15096450),(748,8558326,16386950),(215,16199468,10161099),(443,13707651,16367071),(22,3781149,299717),(407,2457221,592673),(737,16104338,2688173)]
def ops : ℕ := 0x1ffffffc000003001001000c005004802001600a006001c01a00e008803c02001300a0057ffe01200b006002e01900d007803801f00d80740400210110098052024012809c04602b01500a005c03101680bc05803001900cc06c03401a80e007203afff80dc07803e01d810008203d01f810c084044023811408c04a024012409604c028013fffe05202a01340a605102701540ac05902d016c0ae05802e018c0ba05e02f81840d0060031019c0ca06c03201a40cc06a03581b40de07303801d40ddfff03b01c40e807a03901dc0f007903d81f40f808003f820410607e041021411208afff821c1080860490220116090046023411e091047024c13009404a826c13209604d027012e09f04e82781460a005082981440a5fff829c1480a805482a81580ab05682b81600b105902bc16c0b305a82dc1680b805d82f01720bafff82f81880bd06083081800bf061832418c0ca063832c18a0c8066033c19a0ce06903441a00d406a83601a60d606c835c1b80da06e836fffffff06f037c1c40e107303801c60e5076839c1c80ea07483ac1d00ee07803b01de0f107903cfffe0f407afffc1ee0f807c83f01ec0fa07f83ec1fa0fe080040820a101085040c208106086842020e10b086042421c1110878440224119fff845422811608b846022611a08e046c23c11d091049023e12109004a0252126091849424e12bfff84a825812d09704bc26013309884d426413609a04dc27213809d84f027413e0a084f428414609f850028a1430a2051c2901490a5052fffe14c0a6853829e1520a985502a01550ab05442ae15b0ac05642ba15a0af05882b81600af85842d1fff0b205ac2cc1630b485942d41700b385c42ec16c0b685b82e41770b985d02de1780ba85ec2fa1790bf85e830417c0c0060c2fc1860c3fffc3121810c2861031018a0c6063831618d0c8064431e1920ca064c32c1950cc865c33419d0cd8673ffe19e0cc068c33e1a00d0868834c1a50d206a83561b20d4069c3601ae0d606a43621b30da86e03681b70db06e43741bc0de86fc377fff0e486f83821c00e5072039a1c30e707303961d10e7874c3a01d70e907503b21d60ed076c3b1fff0ea87703ba2401208918488242122892048624c123892449625012689384a2254127894849425612a895c4a625812d89744b21e112f7ffc4b826112d097c4c0262132898c4ce26413409984d226b13509b04dc26f13689c44e827013a89c84e627713b7ffc4f627a13c09f04f227d13f8a0050427e1420a0c50c2811448a1451028a1438a2c51e28c1490a4051a28e1488708527fff14a0a5452c29c14c8a6852e29814d8a8853a29e14f8a8054a2a31508a9054c2a71548aac551fff1560ab45542ae1590abc5662b11580adc5682b515c0ae85722b615e0aec57a2be1600b0c57e2c11610b1058a2c71668b185901e2fff8b245962ca1688b3859e2d51660b405a42d616a0b4c5ae2d916d0b605b82e016d8b745bc2e116ffffc5c62e41710b945ce2e91740ba85d62ee1760b985da2ef1798bc05e82f71788bc85ec2f517c8be85f82fd17d8bf85f02ff1808783ffe3001810c0c6083051830c1c6143091860c406163081868c3861e3111898c5062431518c0c5bffe31718d0c6464031b18e0c7463c32118f8c886483231928c9c6523281930ca865832b1980cb465e32e1988cc866633519a0cdc6701e4fff8cd868033b19d0cf067233d19f0cfc6883411a10d0c68a3461a50d2468e34e1a40d2c69834f1a68d47ffe3501aa8d506a43531ac0d5c6ac35a1ac8d6c6b835d1af8d806c43631b28da06c236b1b60d786c83671b50d986dc36f1b4879bffe36d1b88dcc6e03721ba8dd07003761bc0dec6ee37a1bc8df86f83831c30dfc6fa3811c10e1c70bfff1c40e1071238a1c58e3071a38f1c70e4472c3921cb8e407263981ca8e687363941cc8e747383a31d08e8073c3a21cf8e947481e71d30ea3ffe3a71d48ea87623ae1d78eac75a3ac1d80ee876a3b41dc8ec87663b61db8eec7703bc1df0ef4785fff1e00efc7823c51e18f187883c71e48f287903cb1e68f3c7a23ce1e80f307a43d41e98f547b03d71eb0f647b43db1ee078c7bbfff1f08f787be3e21f20f807ca3e31f30fac7ce3e81f80fa47e63ea1fa8fc47e43f61fb8fe07e83f9fff8fe87f63fd1fe0ff87fe4002009008810403204902c81a40a206103882040f209904882241420b905883241520c10688361e9fff907084a4212119080844424240120484e482242120c91248f2461214910486245921c91448d248124491dfff249125092649624b925493049924d126c93849d24f92789464a1250128894a4aa25212989524ab25392bc95a4ac21407949504aefff92c09644b325892e09684b625a92e49744b725d92f497c4bc26092fc9804c2262130c98dfff262931c9904c9265132c9984cd267934499c4d0269134c9aa4db26a13609ac4d926e935c9b44de26e13809be4e1272138884c1e8fff939c9cc4e327293a49d44e827613ac9dc4ed27793c49e04f227a93ec9e64f727d13e09ec4f427e13e4a004fe27e93ffffe501283140ca08505281141ca10509285143ca165112881438a2450d286144ca2851528b9460a325161f606b4a3451b28f9478a3bfff28e1498a425232939480a5052a2921488a5252529694aca5852f29814bbffe53329a94c4a6453629b94e0a6853c2a014eca7e53a29e94e4a7c5422a0950ca8c54a2a2152ca8e5482a49530a8a54d2a7154885a1eb2a810a8a9ffff2a99554aa85562ab9544ab65592ae1568aba5582b0957cabc5602b1158caca564fff959885256a2b395acad056d2b615c0ae256f2b495b8ae45732ba15d4aec5782bb95e4af457b2bf15f0afe5802c195f4b0858621707abffffff2c09608b0a5872c41628b1258e2c8162cb1858d2c7964cb2a5912c91650b385962cb9660b345992cdffffffe59e2ce967cb445a02d19684b4a5a72d216a4b4c5ac2d416a8b5e5ab2d696b8b625b32d816d0b645b82da96e483a1dffff90bcb6e5b62dd16ecb785c32df96f4b7c5c02e21708b825c62e39724b965c52e61734b9c5c8fff9728ba05cf20f9744ba45d52eb175cbb05db2ec9774ba65d42ef1768bbe5dc2f09780bc45e42f19798bca5e82f497a8bce5ec21807b7ffe5ed2f817b8bd65f62f797dcbe25f22fa97d0bf05f32fc97f4bf86002fd9804c0e6042fd180fffe6023059820c0a60a3031824c1860d3071840c2860f3091844c2661930b9868c2a61630d9870c3a61830f1888c3e620310988c8581ec3129890c51fff314989cc5462c31318c0c5c63431598d4c6263631698ccc6463c31b98e0c7263afff98f8c7663f32018f4c826423241938c9264a326992cc9864f32b1940ca26523299950cae65532c198ccb265a32d9980cba66421987bbffe6623329998cc26c03641b04d846c43619b14d8e6c93651b2cd8c6cc3691b38d9e6d03669b47ffe6683699b50dac6d836c9b5cdb46dc36e9b78db66e036f9b84dc86e33741b94dd46e63711bb8dd66e93779bb0de86e7378199c8681f0fff9bc4cd26f637b9bc8dea6f837d1bccdf66f937e1c08dfe6fd37f1c00e027033841c18e087093839c33ffe66a3851c34e1e7133859c38e2a7103889c48e2871638b9c60e3c71b38c9c70e4071f38d1c8ce427223921c94e4c66c21587cce561f53949c9c3f1fff3941cb0e5472d3979cb8e607323989ccce6873639c1cdce7273a39e9cf3ffe1f439d87bce7c7473a09cfce847433a01d24e887463a59d14e947483a81d30e9c7523a79d5cea27533ad1d54eac7543ac19b886a1f93acfffceb675d3b01d70ebe75e3b09d88ec67643b31d9ced07693b51db8ed676c3b69dbcee6774fff9dd8ee27753bb9dc0ee47783bd1decef277c3c01e10f0277e3bf9e08f107893c29e18f067873c51e2cf1a78c3c81e3cf1c67821907efffe1fd21c1e48f267913cb1e60f2e7993ca1e68f3679e3ce1e74f3e7a33d01e84f447a43d29e9bffe1fc3d41ea4f4e7ab1f71ea8f587af3d71ec4f607b23d99ed8f6a7b73dc9ef4f687ba3dc1eecf7c7bf3e01f04f787c23e319b48761fe3e51f0cf887c93e41f1cf967cc3e6fffcf9c7cf3e81f48fa27d33eb9f70fb07d53eb1f7cfa87db3ef7ffcfc07e43ec9f68fc27e23f29fa0fde7e33f31f9cfd47e93f61fb4fe47f63f71facfe87f03fc1fccfee7f13fc9fe8ffc66b21d0800ff7fff3fea000ffe80140420190048053fe200d014807402202d01280c408203901e811409204fffe81440aa06502c81740fa06903081e40e208d03a81b4102085050822413209105282741620bd05482d41720c905683341899c88781f233a7ffd06083633ca0dd07083541a20fd07483941e2105086840421211908a844427211d09084dfff99bccf484c42821250a884a429a12d0a285642ba1490b685942d21610b885d42fa1810c485e43221990c286543421a90ce67d21e87fd0d2863fffa1ad0e687143921d1110901480240d208902482a42520c907484242921690d488a43bffe90c488244d228912487a45523091948da46923891d48f247d240922491a485248925493a4a124c92949524ad25892d43a99f888c1fa4987ffd26c932499a4c526893549ca4dd27493e49c24ed27893d4a0a50d2809494a124fd288948fffa52d28a94a4a6253d29a9504a8a5392a69544a925592aa9624aba5652c095c4ac25692c29684ada5752c69654b225990ee68021c88052ce96b4b4a5bbffe96a4b6a5c92d89704b9a5bd2e29744baa5e52f497b4be25e12fc97d4bfa60bffe9804c0a61130a9864c3a62d3069884c626253149904c6a6453289924caa64d32c9974cca66933099d4cf266d33899f43b1a0887c2044d12683ffe9a14d1a6913529a54d426ad3549af4d626c136a9ad4d926b93629b34da26d936e9bdfffa6e13749c14de27013769b94e127113869c54e3271d3909c94e6a7393989cf4e827293a69d14e5a7553a49d94ed276111a67c220881bffe9db4ef22293a89dc4f327813ba9df4f0a7913ca9e24f1a7a13d29ea4f3a7ad3da9ec4f927c10f09f1fffa7cd3e89f64fc27d53f49f94fba7ed3fa9ff4fe27f9406a015002821404a04502a825414a0b5072831424a0f44619ec884203fffa835420a1321fa85d430a1150aa85142ca1950e2869442a2050ea889448a2350da89d44aa28fff910d44ca2c51528a545ea31515a8b9460a32519a8b5468a3551d28e1476a3951e28f547ca4051fa909482a43522291511667f220080bffea46525a92148ea49526a9294a4a50528a9314aea5352aa9694a8a5652ca9614b8a6252f296fffea5f53229754caa6353029854d0a6a534a9ad4d8a6f536a9b94e0a72539a9c54eaa7653ca9e14e8a8153da9dd506a884471a1488e208fffaa01504a8c53eaa1950ea84542aa25516a8d5472a3d524a905452a51522a9a54c2a65536a9cfffaa7953eac954eaa81542aa2551aa9954aaca5542aa5682b40565ab39684b435a22d2168cb4b5a3ad2968ab495a62b2111e6832220815112b4e5a7ad355a0b535aafffd6a4b515a82d516acb585acad756bcb5f5ad2d816b6b615b22d8bffe8915b1ab496b8b675b32da16d2b6a5b6ad956d6b6e5b8adc16eab6c5b92dd16ecb775bc2dcd6f2b7b5bd2dfd6faacd4491a2488a207fffab4d700b7c5bf2b31708b815c12e0d71eb8a5c2ae19710b8e5c92e3171ab8b5c4ae41722b93fffae5159eb95568ae59732b9b5cc2e6972eba15ceae7173cba05d1ae89748ba55d32e9d750ba95d62eb5756baa5d72b851206812240849763fff5d92ebfffebb05d9aed977abb45daaee5776bb85e0aef177cbbf5dd2f0d780bc45e12f17ffebca5e37ffd792bc75e42f2d798bcd5e82f4d79cbd15e92f517aebd55eb2f697b0bd95ef2f717babdf5f02f6d7c6ad84499a108a02091057ffd128be55f0af997d0be25f4af917d6bea5f62fb57e0bee5f7afcd7e4bf55fb2fd17e2bf7fff88417f0bf944aafed7f4bfc600aff57fcc03600300980cc04607301d80ac09605302d818c0f606b045810c10609ab5112c6862288847ffe8973453049140c1844d305182ac1960b3069836c1c60f3075840c1f612308584ec236133095131fff45219c1844870614b0ad850c2a616b0b9858c30618b0c986cc3561a30e586ec3361c30e9876c3f61e30f987aae04511a1c8a420b5717ffd5c6c436213115880c416243119892c4a627312d888c4c626b14589ec5362831598a4c5456cb157ffec5762c3165556c5b63031698b8c5d62f318d8c2c6463131958ccc67635b1a18d2c6d63531b18dcc6f6382b91146688224883bffec7122a31e18e8c75639b1e58e4c7663e31e98f6c80640b1f590cc7f641b2098fcc85643b227ffec886453211918c8b1f6b241924c986473235922c9464cb24d92ac9b64b3275934c9c64bb28193cca264fb2a1942ad54529a448a621343e21e7ffe87a43da20113889b427a2a11328a6450a29d1528ab45522e115a8ac45ca2e917e8bcfffa2ed17a8ae44ea1f90d885541da09501a7f53ee9f14f5a7953be9d94e9a73538e9c14dda6d5651b29994acab6522bf117c69322c0853ffe68b46132a8894ca965632b595ccb3657b2c1962cb265cb2d196ecba65b32d5970cbb65eb30c8ae690fffa2bd982cc4660330998ccc76643315996ccc664b33d99cccd668b3419a6cca66a33499b2d8066ab6099b4af84619a3089820c463335bffed8166db615b06d876c4b611b0cd8c6c53621b1cd8d6c83651b16d916c9b649b30d9566c2303ffecdc6c7b665b34d9b6cf3675b38da46cfb689b40da66d3b695b46da86d8b685b52daa6d6b6adb58db067a2b9918268d22588359bdfff6d9b37db68db26dab6d9b70db76df36edb72dbf6de36e9b7adc06e0b70db8adc46e4b72bffece06e137219badcd6e6372db9cdd16e83749ba6dd46e7b75dbb2dd56eb3761bb6dda6ee3789bbade06f0b78d9e0ae54621a508ac216fffa3259e6cf16f23795bd0de96f337b5bd6de76f637a9be2dee6f7b7c1be4df96f9b7d5bf0dfafffb7d1bf6cf244fb8019c2dfc6feb809bfedfe700b80dc08e057043829c0ee06705b825c18e0d7093841c22e136712ba518a6962348863ffece467333a99c6cf5674b3a19cacf667cb4219f4cf7684b3e1a18d0e687b429a16d0d689b445a21fff6893451a30cfb675b35d978ca7647b1dd8bec47617b05d7febe75e7aedd73eb875b7ad5dc28e1670bb855a2caf94639a488b62172fffffd07acbf41f32f9c30e1970d386dc3ae1c7103885c3ce22711b895c3ee24714b8a1c54e2b4643455a428b27167ffdc5ce2d2ff38bdc66e3171838d1c70e3271ab8ddc6ce3a71cb8f5c78e4471db901c84e4167e2a4d0fe643202071089bfff465390dc8ae46723b931c90e49725480a400e4d725b93a403203902c81a40f204905c831c9ffff2273941ca28cb7293961ca6e5472ac86dcbce5972d3975cb8e5b907398643123290d48264392197303991a2eae74661a5c8b2219fffabe95fae5f691398dcc4e69733399dccae68735b9b5cd4e7273639d1ce6e70738b9d9ceee75fffaba15f6d2073c39e9cf2e7c73fb9edcfce7d7423a01d04e88740ba25d14e83742ba2dd18e8d90ec8c1d1ee90691abf91ac69823408a3ffe8b0459ba39d28e9274aba4da48e9174b3a5dd30e9a74e3a65d3b21e74dc87e449234924c9211a28ce7507ffdd42ea2676ba91d46ea57533aa1d52eaa753bab2495278755bab6497236910c82a44524c7573ac1a4eaeb45a99dc86e1f7fffb495d5eeb17593acdd74eb875dbaf1d68eb975f3af5d7eec47603b05d8cec3762bb21d84ec769c7ffdd92ecb7663b35da2eca7683b49d9eeb574fba1dcdee5771fb89dc1edf76efb71db5ed9791349e5da8ed56942bfd1a069922e0870d53fff76c3b59a56ed776cbb6dda6ede76d3b75dd0edc91cbb7ddd524e775c946463262930c983ffed263473ba5dd8eed777bbb9de6ef17783bd9de8ef77793be1df726493d3bf249b235910482247726377cbc01a52b114749a708da22dfffa35d5acd1a770a9e9a36ef577d3bf5e02f057813c11e06f067843c1e44723391bc8fa49f252fffa3354f8d2a56e33f9e12f0a785bc39e1b2507883c31e38fc07e13f0e4752547e248e244b20d92ac995f8af1269d2c051b26a823508abffe8d269dbc3de30f1a78ebc7de3cfc678dbf21f8efc17e4bf29fb2fcb7ec3f3df98fda7e73f851a9fff69e3b81e42f307903c65e46fdc7f13f75fbefdb7ef3f81fc8fe67f83f9dfe2fe37f2bf364cd2907fa3c91a7cb0046a9a548aa215fffbc95104ff27fbbfcdfecff57fec95a4d1269929c99e4d927d93549ee4f9293948caaa55327e7997ffdff4ff87fda20dff9008908c8a647b2817ffc9664db27f94abffa50927292d490645521294b4aae012f3469eac151a669d22e886fffeb1055234b1a64ee269cbb8e01500b806404201d00d809403e023013811c056029016810c083ffeaa758134bda32d3f8113cc5e6701781340a604b02a812409e05102b81640ca034ff97f53f4a4d72a88173b95a80b1246c1aa88d822968ffffda38f36816c0e1e6b02f79c40ee07903981d410251503d828c9ba5332949404a4a52f2986a13c45e9103efffbcdd9d9041821411607f29b821c1120a5059956c14e50d27092c48f245121094e4a6a0a8f4a68f2b5d13c65e20f077bffe69b8233b91dcf05582b4141a8305782d4ab20d305895741720d128295acac25632c2960cb00d59fff7a7416de9b06a67741be08f06b83641b60e3080957c20a56729e941c9be4af23f913c83e53f2c58373d25a88b164701a808c0220fffc1c2102f4b7a9421210b0836a941d210d24096c426650b0898444b0e53b2b496e4b1258d2f0fffc175e990737a8c1dd9cf0989514a221170b08454a825b52c795d4aca56d2b7964cb6e5b32a1978cb7a134f4f6a1ac0d1d46ab23588affff07284e9971ea709b84f42c61430b58594bca5c30c9979c2ce5bb2f597bcbd25ed309991cce3fff05e85142d8cbf08779342ea42722b951c3221952f896fcb22571320943c9c64b7242944d10264333c865bd41aa0aea46e1ab48de22f78a7ffd626b1b68ec009a8af5782fc18a11b0a0846428e11d0b4866c34a1c10cc86743421c50e65557ffdaa2aec6973d561c2f6387cc3e21cf0e3867c2e213908f83b418609303180cc005fd2fd1a2ccce6250f606a9ac511be69f22f8877ffef22436bca21a30e484fc3a9e4f0e8849490e1f7244965cb4a5952b9966cb325a1458a38d1c3ffef547bc42461f4f3a43745621a90a48974c8a22133a9b44cee6114d19a1cd42701351a2d511a8ed3988af3d59aa8ada4771ab88dc22cfffbd61eb4f5c576bd8a14d04a853bd7614b28b993485257733e9a0517a5a732599ecda6883488794fffdeceaee7adbce5ec9075854c2de1cb32495249724592ce95e4be65192749a151ca8b7443a44ccfe1faf656aaac551ba6a12308887ffeaef6a335ada90f7986cbade1a730b97dcc2a62730e988cc4261f4be986cc329774baa5cd2e3ffeaf06ab34b65f4cfd7b0c44e5c13129a0bcf61f93539c0cfee7674d39b5ce0e917473a2e510a97939b8893d99ad0b184769abc8e022efffab6dad2d34874a3a21d70fe8803cae5a92e2971c9ce5cd2e5972523a5cf3f8a2251d29154d0fffa385608d3787fb405f2111487742e66933279944e666a536a9d8534a981382a4851e28c1448a74cec622ef3b6b52c5d1d66b023888c5dfffff79e3c55e26f2a7acbda1e7ef3e7b6bda9ed2f707bdbdadefef7c7bd3e01f26f927d4bea3ffef947bf3db1ebcf447973c59dfcee67673ad9d3ce867373959c7ce2670737d9bbcdc66d7365a9d13c888b3ea9adcb194761ac88e423045bfffcce71026983cb6178f6f968cba25f93299754caa6594a8995d29a65b48ca51d28a9434a0fffb55defa67597ea1f5f2b11598acdb26a915a997ce726613cba75d35697b384a46d1d68bb445a524ff2222fb16b62c211e26b323988cbffef816a3be09f0b0ed878be1220f106882c3b220311888cc46a20711b88e44b228712a894c503ffef916a6bdc9f0d171895bc5e25b11d88443c21ab0bb85442420f106082440c20310007f43f4265d3448a0beadadeb1c4779ad88ec2336b89ac5f5bfff86b35b61b10da86bcc025fd2ff9824ba66034d698153ba94b4eca81d40a9d5500fffb561a92f978a1191217b159898cdba68b3869ab4e6a76d39ea77d35e97f4a7a47d1de8bf447a80cf3a2e4fae6b82c751e66b923c88dbffefac8553e0e5d713387944bdf0f30398b4c5e63131a98ccfe6a0d51ea82d472a374f0a845463ffef967c4c51223ef418adc5c266535a9c54e8a6e53fa9e4d42a9e54d4a6152aa92547aa31512aa3b3b48983ec1ae4add4791ad08e82346807ffde8111e98a340a26d331877cd5668d34b9abd36a6b34d8a83d47e9db519a99d46aa635308603571a94f998997ffe2b931b9adcdbe73f3879e54ffaa41504a78d3669834a9a48d1e68c3449a994eca2e8f42681aab11026462030719f5ffff89a4bb26673489a64d626bf35d9af4d726c13d29b8cdc279f3ff9b6cf3285742aa14d0a3ffef9ca0045da7a13b79d04e226e73619a6ccd663b305976cb3e57b2a5946c9d64bb245916c856a694308a2bec9ae6af54781ad48ea235fffbe2df1b1046a5cd2a212f8899a4d1e6c53639c2d48aa43568ab3d59aa71564ab1d58aac35607da3567ffef9d9b23d0e2151489ced0b679b3b59c5d4d6a4b509a7ad37698b4ada4ad1f68cb44dab4cff62bef8c6a7ac1919e68f227883debe8dbfffb57dab707a83cc48224313889ac4ea28f1468a4c64231f18e8a7463231718a8c4c6211ebfff6ba34d5f6b1758aec52a273125886c3d61bb0c1856c2560fb065826c0d603b0057f6bf56acb4028c6be61ab4b1a46d1a688b421afffc5cdee717798e3e2a6cb37589bcddaa1b3899c6d4eaa6d550aa7d53aa9b54caa5d52aa93548862fffdf1cf6e8b045e26e93a49c650d277156aa0254f2a4950ca7a53729894aca4a51f28c944caaa4f52326f9e6af2c791bc69e22f0879f1ffff89eb531aeb0c28a5c48a17f0be8e2c5e62c51c28e0c70237f1be8dec6f23771ba8dcc6e3ffef9b6a734ce32317b8b0c532277123885c3ce1b70c3855c24e0f7063825c0ce0370037f5bf4ea6f42e8e1becdaecb0947a1ae08f0238fffb41910917c7a34ee62fb3ba9c7cef2a7b5849ddd54aa73580aaad5faafb56daa8d5eaaf357847c3586324f9aa00fffe2c93a19bcd0c67a356baa9d4eea4750ba79d36e9874aba49d1ee8c744bac0cef62f4f45682aa5510a6452028715f3ffff8aaa3da2d71528a8c58e29f1968a6c6023331658ecc76232b1d68eac6523a71d28e8c743ffefa18e222d232f1848b3c54227912488643d21b90c485642520f906482640d20390047f63f52af742c8ea3ed9af2af247c9af88fc239fffc66a71d1c89bdac2a7273d38e3cf5ab075b4ad9d5f2b635b0ad7d6bab5b5acad5d6aab535a88e37ffd617198a01c60e5ab3a39bed0ceb0d56caab54faa4d50ea7b537a98d4aea4b51fa8cd44eadacf663b6fa36b1ac851c66a3231888ffff1668b43cb26f937a8b4cde26ef59eabfd672b37582accd662b2f596acad652b27592ac8d641f731cb8ee466e8133c0fffce46b73439ac4d5baab3541a94d4469f34e1a64d2c6933481a34d146b433a98b6bcbd9deaad43798bc7de1affffa21958aac4561ab09582ac055faaf957aabc55daae9572ab855baad956aab4559aac9562ab047f2c8161caf356f7ffd55ca9653f299949ca3650f28193dc9d64df269931c9764af251925c916acd4f0a2fcf47683ab1910e647203871e80b1c9a06c5b27b7fffab8d01a2ff5b2af2d792bc75e2af0d782bbf5deaeed772bb75daaecd7622d5fff8e54e427b1182a17cea2b7159dac455c2ab1540a9454429f14e0a6452c2931480a345142bd14088ebbe81ac0b1f4711a888c42228a9c67639bfffa05d02ac935a0a03d6dac8b644b21d90ac83640b1fd8fac7b63cb1dd8eac73638fffc55239919ca064f0ebd73abaddd68eb17573aadd50ea57513a7dd38e9974b3a4dd20e8d7453b2350ca3b4fba6bc2bd11f46ba23d08e9f70d7afffce52c37435af4d86277f5e6ac2d852c27612b08d842c1f60eb06d832c1760ab04d823ffed5db253e8a7ab3beaf54e96b755a2ac555caab5542a95544a9f54e2a6552ca935482a35514ac2b4368eebef5afab0d47e9af48fa23d7ba7ffe7253a6ae9d74aba35d09d3d73ab9b5ccae5d72ab935c8ae3d71ab8b5c4ae1d70ab835c0a1d7ffec9af75b0b4f12bdb395aded696b1b575aaed516a5b515a7ed39699b4b5a4ed2168db455aeaceb23bcfa46b12c891c86a4232089278a23eb02b412c07602b00d803fff5feafed7f2bf75faafcd7e2bef5f6afad7d2be75f2af8d7c3ffe21fb23cf5ec2ecffaf3d73eb6f59fac3d5beaaf53fa93d43e9ef4dfa63d2be92f47fa33d13ebff4378efbeddaeeb0747b9adc8ee237fffc78675b3dca11ceaa843420a0fd07a83b41ca0dd06a833418a0bd05a82b414a09d04a823410a1efffe81f1859eecf1e75f3979bfcd9e69f33798fcc1e5df2d795fca9e51f27792fc91e45f217b0ed0963cafa56b2ac951ca6a52328897ffeb3e59eac31646b3a59cace166eb3659aacd1666b32598acc165eb2e596acb1656b2a594aca3ffeb24587abdd5beac7557aa5d4fea67527a8dd43ea074f7a75d37e9a74c7a5dd2be947497a45ec9743b8f1beedaf6b3b47d9aec8f623b7bbfffe36b1b48d9c6ca3031b08d7c6ba35b1ac8d5c6aa3531a88d3c69a34b1a48d1c68a3431a07df478a39dfff8cf461a2dd15689f449a21d0f686f431a15d09683f419a09d03680f4019fdcfd6b0ccf06362f71698abc516267121887c7fff3dab1ad092c6761ab18d8c2c5f62eb16d8b2c5762ab14d8a2c4f626b12d892c47622b10d882871fffb244f7ec3f607af7d75eb7f5a7ac7d5deabf547a97d45e9ff4e7a67d2de93f487a37d15ec6f4278f03e9daceb274739a9c8ce227b27fffeccad64b31d98acc3660b2fd97acbb65cb2dd96acb3658b2bd95acab654b29d94aca36506bf7ffec9d632b0f581abdd5d6adf569ab1d576aaf551aa5d516a7f539a99d4b6a4f521a8dd456b33508a3ccfa66b32c991cc6a6233089a7effff9facfd27e73f29f8cfc27df3ee9f6cfb27d73ea9f4cfa27cf3e69f2cf927c73e29f0cf8287d426a077ffe7bd3c69d74e5a6fd3669a74cda63d3069774b5a57d2a694749da4bd246917485ac6d3f68db3dd9a6caf645b19d886c1f6b33d9facfbfffb3dd9eacf3678b3bd9daceb674b39d9cace3670b37d9bacdb66cb35d9aacd3668fffd992c99634b0e5812bd95d4ade5692b19574aae5512a59514a7e53929994b4a4e52128d9454b3e50f23c8fbc6be2cf11f86bc23e08f3fff1fe8fec7f23f71fa8fcc7e23ef1f68fac7d23e71f28f8c7c23df1ee8f6c7b23d71ea8f4c7a3fff1e78e7c6de33f1878b7c55e27f127887c3de1bf0c7857c25e0ff067827c0de03f0077f7bf5ecff43f8ffbefdafeb3f47f9afc8fe23f
open Friedland.Binary.PivotSteps
def mask := geometric 5760 5974
def z0 : State := (groupRows 5760 58 (row 10 24 24 P) 103 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 5760 mask 21 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 5760 mask 21 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 5760 mask 21 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 5760 mask 21 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 5760 mask 21 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 5760 mask 21 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 5760 mask 21 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 5760 mask 21 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 5760 mask 21 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 5760 mask 21 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 5760 mask 21 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 5760 mask 21 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 5760 mask 21 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 5760 mask 21 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 5760 mask 21 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 5760 mask 21 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 5760 mask 21 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 5760 mask 21 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 5760 mask 21 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 5760 mask 21 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 5760 mask 21 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 5760 mask 21 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 5760 mask 22 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 5760 mask 22 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 5760 mask 22 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 5760 mask 22 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 5760 mask 22 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 5760 mask 22 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 5760 mask 22 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 5760 mask 22 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 5760 mask 22 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 5760 mask 22 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 5760 mask 22 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 5760 mask 22 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 5760 mask 22 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 5760 mask 22 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 5760 mask 22 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 5760 mask 22 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 5760 mask 22 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 5760 mask 22 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 5760 mask 22 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 5760 mask 22 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 5760 mask 22 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 5760 mask 22 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 5760 mask 23 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 5760 mask 23 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 5760 mask 23 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 5760 mask 23 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 5760 mask 23 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 5760 mask 23 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 5760 mask 23 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 5760 mask 23 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 5760 mask 23 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 5760 mask 23 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 5760 mask 23 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 5760 mask 23 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 5760 mask 23 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 5760 mask 23 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 5760 mask 23 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 5760 mask 23 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 5760 mask 23 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 5760 mask 23 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 5760 mask 23 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 5760 mask 23 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 5760 mask 24 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 5760 mask 24 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 5760 mask 24 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 5760 mask 24 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 5760 mask 24 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 5760 mask 24 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 5760 mask 24 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 5760 mask 24 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 5760 mask 24 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 5760 mask 24 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 5760 mask 24 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 5760 mask 24 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 5760 mask 24 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 5760 mask 24 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 5760 mask 24 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 5760 mask 24 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 5760 mask 24 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 5760 mask 24 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 5760 mask 25 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 5760 mask 25 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 5760 mask 25 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 5760 mask 25 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 5760 mask 25 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 5760 mask 25 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 5760 mask 25 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 5760 mask 25 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 5760 mask 25 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 5760 mask 25 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 5760 mask 25 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 5760 mask 25 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 5760 mask 25 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 5760 mask 25 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 5760 mask 25 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 5760 mask 25 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 5760 mask 26 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 5760 mask 26 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 5760 mask 26 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 5760 mask 26 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 5760 mask 26 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 5760 mask 26 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 5760 mask 26 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 5760 mask 26 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 5760 mask 26 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 5760 mask 26 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 5760 mask 26 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 5760 mask 26 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 5760 mask 26 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 5760 mask 26 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 5760 mask 27 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 5760 mask 27 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 5760 mask 27 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 5760 mask 27 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 5760 mask 27 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 5760 mask 27 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 5760 mask 27 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 5760 mask 27 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 5760 mask 27 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 5760 mask 27 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 5760 mask 27 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 5760 mask 27 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 5760 mask 28 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 5760 mask 28 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 5760 mask 28 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 5760 mask 28 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 5760 mask 28 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 5760 mask 28 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 5760 mask 28 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 5760 mask 28 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 5760 mask 28 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 5760 mask 28 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 5760 mask 28 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 5760 mask 28 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 5760 mask 29 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 5760 mask 29 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 5760 mask 29 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 5760 mask 29 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 5760 mask 29 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 5760 mask 29 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 5760 mask 29 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 5760 mask 29 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 5760 mask 29 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 5760 mask 29 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 5760 mask 30 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 5760 mask 30 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 5760 mask 30 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 5760 mask 30 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 5760 mask 30 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 5760 mask 30 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 5760 mask 30 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 5760 mask 30 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 5760 mask 31 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 5760 mask 31 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 5760 mask 31 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 5760 mask 31 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 5760 mask 31 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 5760 mask 31 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 5760 mask 31 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 5760 mask 31 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 5760 mask 32 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 5760 mask 32 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 5760 mask 32 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 5760 mask 32 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 5760 mask 32 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 5760 mask 32 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 5760 mask 32 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 5760 mask 32 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 5760 mask 33 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 5760 mask 33 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 5760 mask 33 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 5760 mask 33 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 5760 mask 33 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 5760 mask 33 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 5760 mask 34 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 5760 mask 34 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 5760 mask 34 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 5760 mask 34 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 5760 mask 34 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 5760 mask 34 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 5760 mask 34 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 5760 mask 34 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 5760 mask 35 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 5760 mask 35 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 5760 mask 35 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 5760 mask 35 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 5760 mask 36 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 5760 mask 36 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 5760 mask 36 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 5760 mask 36 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 5760 mask 36 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 5760 mask 36 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 5760 mask 37 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 5760 mask 37 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 5760 mask 37 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 5760 mask 37 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 5760 mask 37 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 5760 mask 37 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 5760 mask 38 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 5760 mask 38 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 5760 mask 38 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 5760 mask 38 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 5760 mask 39 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 5760 mask 39 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 5760 mask 39 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 5760 mask 39 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 5760 mask 40 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 5760 mask 40 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 5760 mask 40 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 5760 mask 40 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 5760 mask 41 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 5760 mask 41 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 5760 mask 41 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 5760 mask 41 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 5760 mask 42 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 5760 mask 42 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 5760 mask 43 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 5760 mask 43 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 5760 mask 43 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 5760 mask 43 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 5760 mask 44 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 5760 mask 44 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 5760 mask 45 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 5760 mask 45 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 5760 mask 45 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 5760 mask 45 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 5760 mask 46 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 5760 mask 46 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 5760 mask 47 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 5760 mask 47 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 5760 mask 48 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 5760 mask 48 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 5760 mask 49 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 5760 mask 49 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 5760 mask 50 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 5760 mask 50 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 5760 mask 51 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 5760 mask 51 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 5760 mask 52 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 5760 mask 52 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 5760 mask 53 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 5760 mask 53 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 5760 mask 54 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 5760 mask 54 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 5760 mask 55 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 5760 mask 55 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 5760 mask 57 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 5760 mask 57 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 5760 mask 58 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 5760 mask 58 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 5760 mask 60 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 5760 mask 60 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 5760 mask 62 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 5760 mask 62 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 5760 mask 63 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 5760 mask 63 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 5760 mask 66 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 5760 mask 66 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 5760 mask 68 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 5760 mask 68 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 5760 mask 71 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 5760 mask 71 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 5760 mask 73 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 5760 mask 73 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 5760 mask 77 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 5760 mask 77 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 5760 mask 81 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 5760 mask 81 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 5760 mask 85 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 5760 mask 85 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 5760 mask 90 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 5760 mask 90 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 5760 mask 96 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 5760 mask 96 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 5760 mask 104 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 5760 mask 104 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 5760 mask 114 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 5760 mask 114 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 5760 mask 127 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 5760 mask 127 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 5760 mask 146 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 5760 mask 146 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 5760 mask 176 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 5760 mask 176 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 5760 mask 232 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 5760 mask 232 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 5760 mask 311 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 5760 mask 311 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 5760 mask 1 z145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 10 24 24 103 P 5973 ops=true :=
  PivotSteps.verify_of_pass 10 24 24 103 P 5973 ops (by decide) (by decide)
    (PivotSteps.append 5760 mask 21 5952 z0 z1 step0 (PivotSteps.append 5760 mask 21 5931 z1 z2 step1 (PivotSteps.append 5760 mask 21 5910 z2 z3 step2 (PivotSteps.append 5760 mask 21 5889 z3 z4 step3 (PivotSteps.append 5760 mask 21 5868 z4 z5 step4 (PivotSteps.append 5760 mask 21 5847 z5 z6 step5 (PivotSteps.append 5760 mask 21 5826 z6 z7 step6 (PivotSteps.append 5760 mask 21 5805 z7 z8 step7 (PivotSteps.append 5760 mask 21 5784 z8 z9 step8 (PivotSteps.append 5760 mask 21 5763 z9 z10 step9 (PivotSteps.append 5760 mask 21 5742 z10 z11 step10 (PivotSteps.append 5760 mask 22 5720 z11 z12 step11 (PivotSteps.append 5760 mask 22 5698 z12 z13 step12 (PivotSteps.append 5760 mask 22 5676 z13 z14 step13 (PivotSteps.append 5760 mask 22 5654 z14 z15 step14 (PivotSteps.append 5760 mask 22 5632 z15 z16 step15 (PivotSteps.append 5760 mask 22 5610 z16 z17 step16 (PivotSteps.append 5760 mask 22 5588 z17 z18 step17 (PivotSteps.append 5760 mask 22 5566 z18 z19 step18 (PivotSteps.append 5760 mask 22 5544 z19 z20 step19 (PivotSteps.append 5760 mask 22 5522 z20 z21 step20 (PivotSteps.append 5760 mask 22 5500 z21 z22 step21 (PivotSteps.append 5760 mask 23 5477 z22 z23 step22 (PivotSteps.append 5760 mask 23 5454 z23 z24 step23 (PivotSteps.append 5760 mask 23 5431 z24 z25 step24 (PivotSteps.append 5760 mask 23 5408 z25 z26 step25 (PivotSteps.append 5760 mask 23 5385 z26 z27 step26 (PivotSteps.append 5760 mask 23 5362 z27 z28 step27 (PivotSteps.append 5760 mask 23 5339 z28 z29 step28 (PivotSteps.append 5760 mask 23 5316 z29 z30 step29 (PivotSteps.append 5760 mask 23 5293 z30 z31 step30 (PivotSteps.append 5760 mask 23 5270 z31 z32 step31 (PivotSteps.append 5760 mask 24 5246 z32 z33 step32 (PivotSteps.append 5760 mask 24 5222 z33 z34 step33 (PivotSteps.append 5760 mask 24 5198 z34 z35 step34 (PivotSteps.append 5760 mask 24 5174 z35 z36 step35 (PivotSteps.append 5760 mask 24 5150 z36 z37 step36 (PivotSteps.append 5760 mask 24 5126 z37 z38 step37 (PivotSteps.append 5760 mask 24 5102 z38 z39 step38 (PivotSteps.append 5760 mask 24 5078 z39 z40 step39 (PivotSteps.append 5760 mask 24 5054 z40 z41 step40 (PivotSteps.append 5760 mask 25 5029 z41 z42 step41 (PivotSteps.append 5760 mask 25 5004 z42 z43 step42 (PivotSteps.append 5760 mask 25 4979 z43 z44 step43 (PivotSteps.append 5760 mask 25 4954 z44 z45 step44 (PivotSteps.append 5760 mask 25 4929 z45 z46 step45 (PivotSteps.append 5760 mask 25 4904 z46 z47 step46 (PivotSteps.append 5760 mask 25 4879 z47 z48 step47 (PivotSteps.append 5760 mask 25 4854 z48 z49 step48 (PivotSteps.append 5760 mask 26 4828 z49 z50 step49 (PivotSteps.append 5760 mask 26 4802 z50 z51 step50 (PivotSteps.append 5760 mask 26 4776 z51 z52 step51 (PivotSteps.append 5760 mask 26 4750 z52 z53 step52 (PivotSteps.append 5760 mask 26 4724 z53 z54 step53 (PivotSteps.append 5760 mask 26 4698 z54 z55 step54 (PivotSteps.append 5760 mask 26 4672 z55 z56 step55 (PivotSteps.append 5760 mask 27 4645 z56 z57 step56 (PivotSteps.append 5760 mask 27 4618 z57 z58 step57 (PivotSteps.append 5760 mask 27 4591 z58 z59 step58 (PivotSteps.append 5760 mask 27 4564 z59 z60 step59 (PivotSteps.append 5760 mask 27 4537 z60 z61 step60 (PivotSteps.append 5760 mask 27 4510 z61 z62 step61 (PivotSteps.append 5760 mask 28 4482 z62 z63 step62 (PivotSteps.append 5760 mask 28 4454 z63 z64 step63 (PivotSteps.append 5760 mask 28 4426 z64 z65 step64 (PivotSteps.append 5760 mask 28 4398 z65 z66 step65 (PivotSteps.append 5760 mask 28 4370 z66 z67 step66 (PivotSteps.append 5760 mask 28 4342 z67 z68 step67 (PivotSteps.append 5760 mask 29 4313 z68 z69 step68 (PivotSteps.append 5760 mask 29 4284 z69 z70 step69 (PivotSteps.append 5760 mask 29 4255 z70 z71 step70 (PivotSteps.append 5760 mask 29 4226 z71 z72 step71 (PivotSteps.append 5760 mask 29 4197 z72 z73 step72 (PivotSteps.append 5760 mask 30 4167 z73 z74 step73 (PivotSteps.append 5760 mask 30 4137 z74 z75 step74 (PivotSteps.append 5760 mask 30 4107 z75 z76 step75 (PivotSteps.append 5760 mask 30 4077 z76 z77 step76 (PivotSteps.append 5760 mask 31 4046 z77 z78 step77 (PivotSteps.append 5760 mask 31 4015 z78 z79 step78 (PivotSteps.append 5760 mask 31 3984 z79 z80 step79 (PivotSteps.append 5760 mask 31 3953 z80 z81 step80 (PivotSteps.append 5760 mask 32 3921 z81 z82 step81 (PivotSteps.append 5760 mask 32 3889 z82 z83 step82 (PivotSteps.append 5760 mask 32 3857 z83 z84 step83 (PivotSteps.append 5760 mask 32 3825 z84 z85 step84 (PivotSteps.append 5760 mask 33 3792 z85 z86 step85 (PivotSteps.append 5760 mask 33 3759 z86 z87 step86 (PivotSteps.append 5760 mask 33 3726 z87 z88 step87 (PivotSteps.append 5760 mask 34 3692 z88 z89 step88 (PivotSteps.append 5760 mask 34 3658 z89 z90 step89 (PivotSteps.append 5760 mask 34 3624 z90 z91 step90 (PivotSteps.append 5760 mask 34 3590 z91 z92 step91 (PivotSteps.append 5760 mask 35 3555 z92 z93 step92 (PivotSteps.append 5760 mask 35 3520 z93 z94 step93 (PivotSteps.append 5760 mask 36 3484 z94 z95 step94 (PivotSteps.append 5760 mask 36 3448 z95 z96 step95 (PivotSteps.append 5760 mask 36 3412 z96 z97 step96 (PivotSteps.append 5760 mask 37 3375 z97 z98 step97 (PivotSteps.append 5760 mask 37 3338 z98 z99 step98 (PivotSteps.append 5760 mask 37 3301 z99 z100 step99 (PivotSteps.append 5760 mask 38 3263 z100 z101 step100 (PivotSteps.append 5760 mask 38 3225 z101 z102 step101 (PivotSteps.append 5760 mask 39 3186 z102 z103 step102 (PivotSteps.append 5760 mask 39 3147 z103 z104 step103 (PivotSteps.append 5760 mask 40 3107 z104 z105 step104 (PivotSteps.append 5760 mask 40 3067 z105 z106 step105 (PivotSteps.append 5760 mask 41 3026 z106 z107 step106 (PivotSteps.append 5760 mask 41 2985 z107 z108 step107 (PivotSteps.append 5760 mask 42 2943 z108 z109 step108 (PivotSteps.append 5760 mask 43 2900 z109 z110 step109 (PivotSteps.append 5760 mask 43 2857 z110 z111 step110 (PivotSteps.append 5760 mask 44 2813 z111 z112 step111 (PivotSteps.append 5760 mask 45 2768 z112 z113 step112 (PivotSteps.append 5760 mask 45 2723 z113 z114 step113 (PivotSteps.append 5760 mask 46 2677 z114 z115 step114 (PivotSteps.append 5760 mask 47 2630 z115 z116 step115 (PivotSteps.append 5760 mask 48 2582 z116 z117 step116 (PivotSteps.append 5760 mask 49 2533 z117 z118 step117 (PivotSteps.append 5760 mask 50 2483 z118 z119 step118 (PivotSteps.append 5760 mask 51 2432 z119 z120 step119 (PivotSteps.append 5760 mask 52 2380 z120 z121 step120 (PivotSteps.append 5760 mask 53 2327 z121 z122 step121 (PivotSteps.append 5760 mask 54 2273 z122 z123 step122 (PivotSteps.append 5760 mask 55 2218 z123 z124 step123 (PivotSteps.append 5760 mask 57 2161 z124 z125 step124 (PivotSteps.append 5760 mask 58 2103 z125 z126 step125 (PivotSteps.append 5760 mask 60 2043 z126 z127 step126 (PivotSteps.append 5760 mask 62 1981 z127 z128 step127 (PivotSteps.append 5760 mask 63 1918 z128 z129 step128 (PivotSteps.append 5760 mask 66 1852 z129 z130 step129 (PivotSteps.append 5760 mask 68 1784 z130 z131 step130 (PivotSteps.append 5760 mask 71 1713 z131 z132 step131 (PivotSteps.append 5760 mask 73 1640 z132 z133 step132 (PivotSteps.append 5760 mask 77 1563 z133 z134 step133 (PivotSteps.append 5760 mask 81 1482 z134 z135 step134 (PivotSteps.append 5760 mask 85 1397 z135 z136 step135 (PivotSteps.append 5760 mask 90 1307 z136 z137 step136 (PivotSteps.append 5760 mask 96 1211 z137 z138 step137 (PivotSteps.append 5760 mask 104 1107 z138 z139 step138 (PivotSteps.append 5760 mask 114 993 z139 z140 step139 (PivotSteps.append 5760 mask 127 866 z140 z141 step140 (PivotSteps.append 5760 mask 146 720 z141 z142 step141 (PivotSteps.append 5760 mask 176 544 z142 z143 step142 (PivotSteps.append 5760 mask 232 312 z143 z144 step143 (PivotSteps.append 5760 mask 311 1 z144 z145 step144 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex5760

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness8112 : BoundedSquare 12 26 :=
  LiftTwo.bounded 12 26 Ex8112.P 8382 Ex8112.ops (by decide) (by decide) Ex8112.check

theorem witness5819 : BoundedSquare 11 23 :=
  LiftTwo.bounded 11 23 Ex5819.P 6039 Ex5819.ops (by decide) (by decide) Ex5819.check

theorem witness5760 : BoundedSquare 10 24 :=
  LiftTwo.bounded 10 24 Ex5760.P 5973 Ex5760.ops (by decide) (by decide) Ex5760.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness8112
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5819
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness5760
