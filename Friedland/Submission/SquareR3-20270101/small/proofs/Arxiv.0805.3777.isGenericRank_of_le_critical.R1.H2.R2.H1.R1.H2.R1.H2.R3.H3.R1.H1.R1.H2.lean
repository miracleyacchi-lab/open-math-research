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
namespace Friedland.Binary.Ex7500
def P : Array Point := #[(551,19099313,28435158),(3287,25628024,2117514),(1045,3956696,16624043),(3117,15082418,15845921),(2669,12737774,26465165),(860,3149406,16369754),(117,29974746,28043624),(1597,14521254,20382237),(3123,25741539,70668),(2851,14944715,8936571),(2956,26904829,7675987),(2422,31718022,3430175),(3693,10651172,1026430),(92,853822,21795152),(2218,308867,31512617),(3610,12791092,23034576),(888,32515609,14163882),(2974,974448,17704306),(909,25625554,14693070),(3847,16636699,18550890),(955,11599782,7746596),(2773,7341074,25533170),(1883,31952022,9723458),(3795,721075,13964682),(3431,30744914,18671509),(3778,21551823,3355453),(762,21117580,33304231),(2965,28855018,9945212),(496,24935865,11163398),(3669,24209000,32656927),(2914,16804050,31421732),(3962,14163561,17036164),(3400,30540743,22491723),(778,10179359,9534807),(2407,32663609,29611082),(2046,28393674,31571818),(2070,13198758,19763637),(3496,1158495,16113744),(995,24955460,26756447),(1656,13902071,22305092),(709,12318632,18414631),(3616,23590134,26032792),(2763,24770401,12572948),(355,14729109,22272017),(2083,3621573,26120200),(671,17479793,28184097),(1611,12432678,16431388),(3002,992372,15747771),(179,10352530,23601587),(3475,32990306,20629625),(2430,19400365,13207014),(2651,5715971,5657086),(2058,7614754,32953024),(51,25854467,6694659),(2211,30872978,28866535),(2246,7790539,13571254),(2105,11536883,31959503),(3472,19387577,11853914),(1881,30526313,9035520),(2701,18387705,20432798),(3921,24474609,191567),(1572,26295107,28754442),(3361,32032615,29735253),(3844,24847172,17196645),(3315,4336892,17403956),(3185,18836045,6894942),(1746,31867291,1883186),(1971,29192697,12238511),(2335,18602618,6705499),(3855,16935609,13871404),(1987,27291548,11971885),(1698,11612449,53176),(2206,18123070,20920835),(3222,20550495,11111130),(1877,20127801,938685),(3296,7704267,21319517),(726,18480314,19611253),(741,28890664,3073634),(3271,18489470,26746156),(3487,27395093,31237500),(1046,1089148,28244270),(3865,22585943,2364027),(341,29127868,560045),(1856,488552,25304917),(3095,9435395,8373819),(1101,3673829,26752537),(2560,6194490,11556914),(1190,2332550,5619372),(654,8563632,17695950),(3900,5642009,22033737),(1118,21750077,23876996),(1207,15257255,23576202),(1319,16659563,15897118),(468,793045,10469149),(1584,11520662,14123688),(3262,6309553,8671165),(446,8504645,30192899),(2991,17116652,32773899),(857,32398936,20322197),(1769,27415302,32734142),(86,7562298,599434),(1628,4914441,1185346),(2945,32208676,5376346),(1826,23642642,16988922),(2778,14316503,18277172),(3409,7402100,32781880),(3997,21165191,26770091),(2847,17334204,15127849),(915,17579014,21760265),(126,13250579,22645973),(2359,26957145,10779221),(2703,21171098,14304234),(241,24744758,10019554),(515,32477446,7117959),(3587,1591829,10280630),(290,28806964,2565108),(1272,30775331,31517290),(1221,24959200,5308560),(1705,18956266,8467733),(535,284551,18814552),(3600,28538940,1272268),(2420,27494976,7301121),(3942,30226269,19135441),(1888,5755159,27780156),(3555,29188545,32674475)]
def ops : ℕ := 0x8008006005003802000800a004803000c00e006802c01e010008805002401300a808002dfff00c006403602400b806803a01c00f008804601f012808405202a015809804e02c01400b405c03001780c406603401900d806e03801d80d407c039fff80e808203d01e00fc086042020011008a046023812c092048026013409404f02701580a2050029014c0a9fff02c81540ae05802f016c0be05a02e81700c006103181940c806203381980d606d03401a40dc06c03501bc0e407003981c40e807703d01d7ffe07603d81e00f207e03e01f40fe0820400204108086041822010a08a045823c10e089046023411dfff0480248122094049826412a09804b826c12c09d04f027013409f05202801420a3051029414c0a805482ac14e0ad05502bc1580ae05882c81600b405e02e3ffe0b305b82d81740b505f02fc1720c006082ec17a0c406103141860c906603181940cb063fffc1900cd068033819e0d1069034c1ae0d506e03501ac0d906d03601b60de06e837c1c20e307203801c40e607283a01ce0e907503b01d60ee07683c01e20ef07a83cbffe0f307a03dc1ec0fb07c83e01f40ff07e03f42000fe08184082021050820418211fff083842421610a086843021c110089843c22811208d045822211708a846423011b08e047423e11e0910480242125093848c24812a0940498258129fff84ac26012d09904b825e13709884cc26a13409c04e827213c09d84d827e13d0a1050027c1410a205142941470a40534293fff0a1853c28c14b0a6055029c1520a8054c2b41550a885582b21580ae055c2ce1600ae856c2be15e0b185842c41650b305902d5fff0b485b42d816e0b405ac2e21700ba05c82ea16f0b985dc2ec17c0bc05ec2fa1790bd05fc2fdfff0c086003041830c286103101870c306283161890c6063831e18d0c8064432a1930ca06583241980cc866c32e19f0ce868c33c19a0ce06883401a50d38687ffe1a40d306a03541ad0d486b83641b00d606ac36a1af0da06d83621b30dc06e43781bb0defffc36e1c00df06e83861bf0e087083881c80e3071439a1c70e587283921cf0e8073039c1d10e907503ac1d50eb874c3b21dc0ed87743bc1e10f0077fffe1e20f187903ca1e60f387a43d41f40fa87ac3d81e80f787b43f41f60fb87ec3f01f90ff07f03fbfff0ff880840620013909c44ec27313b89d44e827914009e84f627c13e89fc4f027e1408a105062851438a185122881450a2c50428d14a0a305202051488a3851ffff1498a4852e29814b0a6853829b14a8a6453a29f1500a785442a11518a9454c2a71527ffc5562ac1570aa05542b01548ac455e2ad1590ad056c2b71598ad45702ba15c8af057a2be15f8aec5802c11610b0c5882c61628b1c5922cc167083859bfff1650b205aa2cb1678b485a02d11698b645ac2d816a0b6c5ae2dd16d0b705be2e11700b785c62e21728ba45c9fff1750b9c5da2e81758b985e02ef1788bc85d82f31770bd85e82f517b8be05f22fa17e0bf85fa2ff1800c085f63011828c1c6102011830c27ffe3041850c4060630b1870c3461e3111860c4862a3141898c5862e31818d0c6463831e18dfffc63a32018f8c846443251930c8c65c3241938ca065232b1960cb466432f1950cc066a3311998cd066c33819b8ce867233d1a00cf067c34119f8810677fff1a10d1068a3431a40d1868e34b1a60d2469434d1a70d3c6a23501a90d4c6a835d1aa8d646affff1ab0d6c6b035c1b08d686bc3601af8d8c6c43641b30d9c6d03691b28da86d636c1b68db86e03731ba8dc86de3711ba0dd86f63781bd0df46ee2071bcfffc6f837e1bf8e007043831c08e2470a3871c20e3070c3881c50e2c71c3901c88e487283931c6fffc71e39d1cb0e547303971cc8e7873e39a1ce0e8074839b1d08e947443a31d30ea074e3ab1d48ea875a3ac1d78eb87663b01d88ec87683b61da881876ffff1dc8ef47703bc1dd8ee877e3c01e10f107823c31e28f2078c3c71e48ef87943cb1e60f3479ffff1e80f387a63d21ea0f447ae3d81ea8f6c7b23d61ed0f787b83df1f08f747c43e01f18f9c7c83e51f40f987d43e91f58fb07e03ee1f78fb47e420ffff8fc47e63f51fb0fdc7f03f91fa0fe88083fc1fd8ffc7fa400200901c8043fe2019018814408202902fffe40d204903c81840e2081048826415208905c82841620d106083241b20e107483c420210907c844423212109884a42721410a485442b2160823ffe42d21710cc85e43021890c887043421a90dc87243621d10f487643c21f910087c441221112088dfff222110c898445223912889a44e22791408aa451229114c8ac45422b91608b245a22d91748b846023291788d446723311b08d046b23491b48dc20a2717ffc8e247423791c88ea47327313909ce4e327493949d04ec27513b49d64f027713bc9e24f32797ffc9f24fa27a13dc9ec4f527d93e09fe4fe28014089f850328094209fa504283142ca18509282941ca1450d2881444a2450e2899454a1e51423b0827ffe51d28c145ca2c51928f1468a3651c28f9488a405232941484a4a52429314a4a4e52b29614b8a55fff29694c4a5e53029914cca6853829b94d4a6c53a29d94f0a8654429f94e4a7c53d2a09500a845452a3151ca985492a41528a9e54d2a595388ee211fff9544aa45562a99540aa85552ac9574aae5582ad1570ab655f2b01578acc5612b1158caca5682b39590ad5fff2b495b0ad656e2b815bcae45742b895b4ae65772ba95f4af05762bc95ecafc5812bd15f0b065802c11614b0e5842bf9618b1658923d0857ffe58a2c41630b2058d2c71644b1e5922ca9658b305932ca165cb3259c2cd166cb3e59d2cf1684b405a2fff968cb4c5a42d2969cb505ab2d496a8b5a5ac2d896c0b5c5af2da16d4b665b22dc16dcb6c5b92dd96f0b745bd2df16fcb805c32e097088e020dfff9710b8a5c62e5171cb925c82e59730ba05cd2e7174cba45d12e79750bac5d52ed1760bb25dc2ebfffcbbc5dd2ef9780bc45db2f19784bc85e52f3179cbd25e82f597b0bda5f42f717a8be25ef2f917ccbea5f62fb97c0bf05fa2fc97f0bf65fe2408840bfa5fffff9800c02602302180cc0a60a303182cc10609306181cc1c60d3079854c2261030b1850c25fff30c184cc2e61930d987cc3a61c30d1880c4662230f1884c4a62631218a0c4e62a31598a4c5863031698bcc5c63331898d0c6c63231b98d48f221331c18e4c7663cfff9904c7a63f32118e8c7c6403221914c866463239920c9264a3259930c9a64e3279944ca1fff329194cca865532e9958cb265832b9978cb465f32d9988cc8661330198ccb8665333199ccd466b33419b8cd266c33699bcce467123f085ccea67333a19c0cedfff33b99e4cf067a33d99f0d0267d34399f8d046803419a10cfe6863429a20d1868a344fffcd1668e3481a4cd1e68d3491a54d3269134a1a60d2e69634d9a70d3469e34e9a84d406a23529a7cd466a63541aa4d566a73521ab08f6212fff9aa8d5c6ad3579ac0d626b43591ad8d6e6b83599ae4d6a6bb35e9afcd7c6c03619b04d8e6c23627ffcd8a6ca3631b20d926cf3659b34d9c6cc3689b58db06d736c9b6cdb46dc36e9b7cdbc6e03709b88dc66e43729bacdce6ea3741bbcdcc6e923f8867ffe6f13761bc0de46f437b9bcceac7543ac9bd4df67583aa9d68eae75d3af1d70eb67533b09d80ebffff3b11d8cdf27663b29d90ece7693b51db0edc7683b59db4ee47703b79dccee27753bb1ddcef27783ba1de8ef677c3c09df8f0077d3c19bd8900214fff9e08f0a77f3c21e18f1078c3c39e24f1478b3c69e3cf2078e3c91e4cf227943cc1e54f2c7973cd7ffcf367993ce1e78f3a7a23cf9e98f427a03d19e90f507a53d49e9cf547ac3d59eb8f5a7af3d89ec0f647bd3d99ed0f6e7b53dc1ee4f746f8243885bffe7b63dd9ef8f7e7c03de1f14f847c43e39f0cf827c83e31f28f927cb3e61f3cf9c7d33e69f44fa07d4fff9f64fb67d53e91f58fb47dc3ec1f5cfca7dd3ef9f98fbc7e13f01f88fc67e43f39fa0fd27eb3f61fa8fda7f03f91fc4fdc7ef3fb1bf490821b3f9fffcfee7f43fa9fe8ff07fc3fe9fe4ff67ff3ff20050068024022001010805403201d01280d4052031017fff407203d020816408a04902881340aa07102e81840d206d03281d40fa079040821411208d048825413a0a504c82841620a905a6fc241886905dfff415a0c106683141aa0bd06483641a20e107283741d20f107c84341fa0f50768404212105088845fffa12908c847424a13d09084d427212d09885742821490a685442b21650a285842aa1690bc85d42da1710be860430a1890c88664319bf890421c432fffd0ce868435a1b10e286a434a1bd0dc870436a1cd0e487643a21e50ea87743da1e10fe87a43e22050fa87e4422203ffe882441a21510c888443a229116889447223512688f448224511889444b224912e89544c226913289b44e228513c6d022f87b913bfff44fa28d1408a5452228914e8a645422a91528ad457a2c11568ac45722c516a8b245ba2cd1688b6fffa2ed1708bc45f22e51748bd46023111848c145fa30d18a8c7464232518c8ca465a33d19c8d046623351a28d2469a3551b08d446b9be890a218fffa3591ba8df46ca36d1b48de47123711c28e0471a3911cc8e7472a3a51d68ef47423a91d88ed47723c3ffe8f147923d11ec8f5479a3dd1f08f947da3f11f48ff47ea3f9200902483240520a904484a40d20e908485242d21890d487a44521c6ff2440877ffe912489a441228915491245922e91a48e246523a91848f248123691f490a48d248925493249d259fff494a4a125c92f49824c526693549b24c926893849ca4dd27493b49ea50527c93f4a025252849504a3a5292989484a7a52d29a9534a71c0890c220fffa5452ac9554a925652b49544ac255d2b695c4aea5953929604e2271538c9c84e5271d39c9cb4e6273539ffff4e827453a49d34ea27553ae9d94ec27593b69dc4ef27693be9e24f027853ba9e34f2a7913cc9e94f427b13ce9ea4f5a7c12c2700245087bffe9ee4f7a7c53e49f44fba7cd3ea9ed4fb27e53f09fa4fda7f13fca004fea809402a054ffa80d408a06fffa81d412a08505a82941aa0c509a83d41ca145082845424a1550b2865430a1b50ba869438a1d510287943ea255112891442a234b39c10912222513289fffea2951428a9458a2b517a8c1464a3651aa8b9462a2d51da8cd468a3751c28e5478a3d51fa905484a3afffa901486a4451f291948aa4a5242941492a47525a94949ea55527295d498a4d529a9454b2a5452b29614baa5c52d29852c6705245888d4bffff531a9894b6a5e53029a14c8a65533299d4d8a6d53829a94d2a6e537a9cd4d6a7153929d54f0a7453bfffd4f4a7953e29ed4eca7e53faa01502a7d5412a0d508a85544aa1950ea8b546aa29510a8c547aa49520a8e54b2a4d52aa984b31c20918226fffaa5d522a9a54daa65528aa054faa75538aa154f2a8d544aae552aa9154caa75542aad552aaa557aab1560aadfffaaed562ab555b2acd56eab255a2ae1572abc560aae957aabe5602afd584ac3563ab1158aac65652b25596ac85662b3d2c870324688855a2acefffab4959aad356c2b415aaad456b2b5d5b2ada56dab795c0ae256e2b8d5beadd5742b915c2ae7fffab955ccaea575abb15d2af3576abb95e2af25782bbd5e8af757aabe15f4af657dabe55f8b0157eabf95feb02581ac0160ab064b11c2491c227fffac21608b09585ac1d614b0d5872c3d618b125882c4d628b1158c2c5562cb1958d2c6d63ab1758f2c81648b1c58fac8d64dfff590ac8964ab27594aca9656b28596acb165cb2f5982cc5664b3359a2cd966ab3b59bacf1674b3959eacf92546ba2248761670b3f5a0ad01685fff5a22d0d68ab465a3ad55692b485a5ad35694b4c5a72d416a4b4f5a8ad4d6affff5aa2d656b0b5b5ad2d596b8b625af2d756beb605b0ad956ceb665b42da96d8b6b5b1ada56e2b6d5b82d916deb6e5b9adc96eab744b41c289222285bbade16f5fff5bb2ded6f2b7d5bfadf16fcb805c0ae15706b845c12e1970eb895c52e31724b885c5fffd71eb8e5ca2e4171ab915c9ae6572ab965cbae69730b9c5cdae75742b9f5d02e8974cba55d22e8d74eba85d4aea9756bad5d62eb92d270d24788afffe4785d7aec1770bbb5dd2ec977abbc5dfaf01772bc45e0aef978abc25e32f0d790bc75e4af29798bd361b2f2c927fff61c2f5186ac3761cb0ed878c3a61eb0f9886c4061fb121888c46620b11588ec42628b125894c4c626b13d89cbce4af9bb88fa20cfffa5ad2dec50629b1498aec5462ab1598b2c5a62db1618b8c5d62fb1798c2c60631b1898cec65634fffd2d496d63331a98d0c6b63731b18e0c6d63931d98dec71639b1d58e8c7763cb1e18f6c7c63f31fd8f4c80640b209906c84642af552d870c24c08abffec866442f45912c8b646b231914c87647b239920c91649324d928c9764c326d932c9564e327993bfff5eb326993eca0650b28d948ca2652b2a194eca6654b2b1956cb1656b2b9954cb065a32e1964cb6659b2d5972cb765e32e9976bd84b89c2c9322295e932f5981fff65f330597ecc2662331d98ccc3664b32998accb666333d99acce66833459a4cd366a7ffd7aecd566b33659aecd866d33719c0cde66eb36d9bece4671338d9cece567333a19d6ce967633b99d4ced678b3bd9f0cf06792f692dc70f24b88b7ffecf367b2f759eecfb67a33f19facff67cb3d5a04d0668033f9a02d08683b40da08d09682b42da19fff5ee3439a1ad0f6853441a22d1268eb461a2ad1468cb459a34d1b68bb471a3cd1f6903491a42d236943495a4cd22694b4b5a4ebd94b81c4093c22efffb4b97bcd2f69534ada66d3169a34d5a72d3269b34e9a60d3b69c34f1a7cd3d6a03509a90d3f6a1b51da6ffff5edb505a92d446a6b529a8cd4e6a8352da98d4f6a8b549aa8d566a9b55daaad596adb561ab4d5c6aeb57dac0d646b0af812ea70e24e88b1aca9746b1b5892edfff6b335a5aced686b5b5a9ad8d706b6b5bdadcd726bc35cdae2d756bb35e5ae9fff4bcb5f12e6d7e6bd35edafed7d6c0360db0ad846c13605b12d876c33621b16d8a6c63635b1cd946c8b63db26d956cdb649b2ebdf4bd1c489362306cb7ffdb32d9d6ce3661b34d9e6cfb681b42da46d1b695b44da86d53699b4edab6d636bdb5adb16d77ffdb64db46d836ddb66dbf6dab6d9b70dba6deb6e5b7cdbb6de3701b86dc16e3b711b8adc96e33721b94dcb6e6b731b9cdcf6e8af852fe71324f88c7ffedd26e83751ba6dd86eab759baeddf6ef3769bb2de26f1b791bc0de66f0b795bd8de76f437a5bd5fff6f5b7b5bdedf06f9b7d5be2df66f937ddbf0df96fe37e9bfedfb6feb7f9c00e01703b809c06e057033829c10e04704b82dc24bea4bd9c50934232708b841c2ae1770a3859c26e1870cfffdc34e1d75338b5d50eae7553aa5d4eeab756bab1d5eeb07593acfffeeb175abad9d72eb475dbafdd6eeba75c3af1d82ec0763bb09d88ec37633b15d90ec97653b31d96ecd76a3b45d9ced07152fad2f871724e08d5c57fff7693b3dda6ed576d3b61db2edb7703b71dbaedf76f3b89dc6ee1774bb91dcaee6773bba1de9fff7753baddd8e29776bbb9de4ef177abbcddf2ef677c3be9deeefb77e3bf5dfcf0077fbc09e06f01782bc11e16f077853c35c58be44c01c4494022f4c0fffde18f064bebc45e1ef167883c49e26f147873c55e2ef1878cbc69e36f1c78ebc81e3ef2378f7ffd304985793bc99e4af24794bca1e54f2b7963cb9e60f2d797bcc9e62f35799bcd1e6cf3879ebce5e6ef3c79f3d01e7ef4171a2fb530671825088d9e86f42fffbd11e8ef467a43d15e96f497a63d35e94f517a93d39e9ef567a83d5deaaf5b7ac3d65eb5fff7ae3d75ebcf607b0bd7dec4f637b23d9decaf667b5bda9edcf697b83dbded0f727b8bdd1eeaf737bbbdedeecf797bd3de1c5cbee4c31c549442337be7ffdefef7d7bf3e05f00f827c3be0df08f887c4be29f18f8d7c5be39f20f8f7ca3e49f26f917cb7ffdf2af977ccbe75f34f987cdbe95f38fa07d0be89f46fa87d33e91f54fa97d63eadf5efa77d6beb9f60fb17d9bed1f72fb27182f9930871925188ddf6cfb57de3f03ffefba7df3ef5f7efbb7e0bf09f88fc37e33f15f8efc87e4bf29f98fce7e5bf3df9bfff7e93f4dfb4fd47eb3f6dfaefd87ee3f55fbcfdf7f1bf65fbafe57f0bfb5fc0fe67f13f91fd0fec7f93f9dfd6fef7f73fc1c5ebf04bf1c6c9482397f8bfcfffeff97fa3fd9feeff57fdbfe1ffcffa7fe3ff5fff001800401200b0078034022017010806fffe01300a807403e019011809405202d01380c406a02b01780f406603b01f810409204d022810c08e04b02781440a60570317192fbd30e71625288d3fff02e81838c605f02d81540b206703681bc0e606503881e40ea07703f81f40f6081044820c122084e1c821fffe08d0478264116095051829c13e0ab050829415a0a905782f41620b905a82cc16e0bb05f83241860d1069837c1adc6abf14c49c7095623afffc1b20d507025341c60db06088c446a0e711988e445e23d11b88fc476241121891448e24d1258927ffc94f12a83b44b20c5127894c4a225b130895c4ba26313289e44ce26913589b44de27313889d44ee27b14089f44fe28506e719afd13107222540903fff09a83d45062871448a2c52a28d14b8a3c5262ab14d8a6453e29d1528a9c5422ad1518ac456a2b3fff8abc5720e91548adc1de2bd15f8b1458e2cb1608b445922cd1678aec5b62d516b8b4c5be2d916e8b845ce2f31718bac279c74bf24c51c8495423ffffafb213717485045ca2f117c8bec6022ed1778bdc5fa2ff1838c2460a3171818c2c62a30f1868c47ffd7eb0a18c8462613918f8c6c6323231958c7465232d1988c9465e3351998ce46763411a28cdc67a3471a58cfc69234d09d71bafd93267232590905c6d1a18d3c6a21451aa8d5fffe3611a98da46b635d1af8d8c6ca3671b58db46e236f1bb8de46e6375fff71c46f614d1bf8df47023831c48e4470e3851c98e3471e3951cb8e6c73a39f1cc8e9c7463a51d98eac7623a91d08eb4295c84bf34c59c68952238fffc27e3b91d78edc28e3b51df8eec7823c31e38f147963c91e68f447a63d51eb8f3c7ba3db1f08f67ffe3e30b48f942923e71f68fc47be3e91f58fd47e63f91fe8fec7ee4012028ffc806407206902c81e409209904482e4270a771e2fe1318725258890e419fff906c82892520e907c84642921590b486a42521c90ec86643f21790dc86243d220910c88e44bfff9114898929227914489245722d91548ba46122f91648c646523491ac8ce46f23691dc8e247923991f490647524391ec2adc72bf94c69cec9942592587ffdc8723f924491248f246922c902497249925494249f24e92649364a325292b494e4af25492afffc96925a92c38fa4bb25992f49864c525c92fc9824c9263932c9a64cd268935c9b24db26e937c99e4e327093549ce4e50b37222fdd32472925c091fffee455fd49fdc8d27693bc9d64f527993c49ee4f927d9404a0650727e942ca0a50f2849434a2a51f288fffb9217c528c711ca2651728e948ca425272969494a5253529594fca5e53129994eca8253729c94f4a865452a3952c2ddc8ebfc4cc9ca096e24685afffe1772a4953caa25532aa9564aae55d2ad958cac25672b2957cad256b2b695c4af65732b795d42b2577fff961cb065810729614b1258b2c69654b1e5992cb9644b2659b2ce968cb3e5a52d5969cb525ad2d09c4ce225c10ba725afed32071f25708f7fff2d74cb4b665bd38a9c6ce2e71938e9c7ce4a7273909c8ce567293969cc4e6e72f39a9ccce7273dfff96d4b6e5bb39d9d224ae7433a59d1ce8a7513a69d6ce9e7553a99d64eca7673ae9d5cec275f3b69da4ed67773b796fc2a1c9cc044cb9c9896a244724b86fffee1f710b929c9ae3d6f7393dc76e507263949cb6e5d72fb979ca2e60730b98dcb8e62732fffdcf0e6472b38fdc40e0c6fa376db84da96c835ddabcd45696344d9f4ce166432bd92cc7d632312e7633bd9df4ef25c30b6733302135a73c265896bffebfe733cefe5c53c39e24f027853ba9e2cf1a7933c89e3cf067953cb9e74f3679f3cc9e9cf527a13d75fefffdca73d69ec4b8e7b53d99ef4f7e7c33dc9eacf6e7c13e29eecf8e7c93e69f2cf9e7d13e99f74fb67d93f096e42e1cd2bff4c71c7495823b7354bcffff3f197a4fca7df3f69f9cfd27eb3f79fccfe27fb3fa9fe4fee7fd3ffa035006801405a014b99cd9fff97b502a80f408a06502e81b40fa075046813410a095052827416a0c506e82b41aa0cd05e84341fa10507a6170b9734300131e71e25688f180ffffa112652847424a13d09a84b428a14d0aa85742ca1750b6867430a18d0ca85f437a1ed0d2877fff4cd50ea870c03a1e50e688343fa1f5102885443a22511688f44aa23512289344ba26d1468a9450a2661aa8a745597c4339cdac0c4cd9ca8972248fffb9ae5f52f5a2b514a8af458a2dd1828b345ca2d51868bb45fa2f518a8c7464a32d1a68d5466a35fffe8d946f97939068db2e4a3751c28e5471a39d1d28ed475a3bd1e28f347ba3d51fa8f947da3fd20a90d487a41d2165ef0bd73a302935673a2648963fff2e79744bb25cb2fc975cbaa5d32f997dcbf661930f9874c3662331298a4c4262b31398b4c5e63331afffcc6e63131c97f4bb65b12bc9534a364e925b92148a64211f78ef47163591938bd458629112fa4461ae91348d9924335cdec0b4cf1cb497824b6eefffdc3d2bf7114afa90948ca45d22a92348fa47525a921493a495252937495a4be1b310b86da4c39ee64b32672ad273fff49ea50b77293b4a0a52528a94f49fa51d29694d4a8a54e1bb109883a5561bf0e1886a5652ae5ff0637122ecd2866d223087c1ce1fff86652ba95b4b0a57d2d69694b1a5c52da96f4baa5de226979871c3a627311189dc4f627f1414b9fffb9ca97b4be868530297f4c1a61531298b4c3a63e22b0e74c6c43e1eb0ef8a1c5c628f117872c46e2da9914cd9944345ceec064ca9c90966242fffc33e1ab4cf993d32a99d4d0a64d34a9a34d5a69d35e9b34d4a6b536a9b74d8a6e537a9c54dda6ffffe1790d2994d3829cf4e6a7453a69d54eda75d3d29dd4eca78d3ca9eb4efa7853e69f74f3a7d53db1198cea80d3fe6570da747307136073f2670977ffee589955402a07502a825426a0f508a82d42aa0d50ca87d436bf38bca85e33f1278b7c68640716b51a737544bfff518aff4bbebf7519affd476bf551bafe57f6c01905c69d80ec0b8d1c5fe29b11f876c486402c1151f99642fdcb4be94bc1c1c92c225fffccba9c34fca8e54869f14f7a90543aa45523a8f5492a4d525a94d49ea5b52aa9654aea71528a98ccbffff533a9a54dea7f532a9b54baa234fea71d33296749aa40d1a289f436a0ed0127d73d29dcce831498d2b0154d665b0d473ab03533872b25d092580bfffa9dd4ea67b539a9e54fac03604b03584ac13613b0a585ec2d8d5b0ae3631738eac74e3a31cffff9983006a81618a9ed506a8961eb0cd86aa8561bb0fd872c438ecc81641ac3b8d4c5de28b123878c54e3aec5b54b9a1434dcfac1e4d89d0099e25efffb9c615331ea89c12663f622b15d532c6162cb18d8bac69637b17d8dac6b8a5c5662ab1838dcc5d7ffdcf304b998c2be60354db19552ac75633c5ed912c77645c61636b17d8dec77e3c31e98edc7ae3bb207904b23553e6810d673f307d35c73d266096fffee7699fd58eaa154eaac555ac71647aaa5922c9364bb255932ca764db27d952c9d650b28d976cbee8ffffccfaa21565aa8d54aaa7566b2f5982cc7661b33d992ccb668b31599acef669b2958e6c41607c8ce476cd55579a0c395cf4c094cc1c9c96c245fffd5920f3568b35d9b2cdb676b3c59f318b8dbc79d9e71e38d6c83e42723991ec8fe46f241965c8d55b3fff567b3d59fe0f967bb4061f3151895c7059f71878f7c8464cb24790dc7d638718f8aec4b61f7267934b40d5aa6af0e6740b03d33e72e25e8933fff0e983accde6875149a25456cfd682b42da0ed09690b435a3ed2b693b48da4ad29696b4d5a5ed33fff83c435e66931d9a2da6eaff569b4f5a62d5369db545aaad3969fb56da8ad13670b2bd8fac4b60cc8964d6d575179a343a1cf8c104d01cbc97c24d991fffe64157db57dac2af96acabf5ac6d5d6c1b595acf2156c4b5a5b0f2578d7c89e433243927c9b4d22a87582b617ffead72eeb5adb1ed976c5b635b22d936cab66e4ded99911c7c637f18d8adc4a61ef24d929b6d56066450aa7202f3d2bc6ed23e082ffff34ab675616b076d1b6ddb76db96e0b6f64e2dbf6e4c9cdb8edc593aca5e4fb27993bca6e53329d580fffdb86d6d588b7b4bc2de76e5b73dbd2def6fac3ce54715793fc92e43f1ed8ddc62648b12594fd87654adf95849acc3b1d0ac144d19cc8982250fffcd26b0d70cb73632325192ac876507281942cb3dc37287955ca2e5a32a1957cb265f72ff966cd7fffeb13347b87e5a748da2dd0a67ef3c59c9cd8665f2fd96bca9e4f724990bc7963671818a7c4761d75b9a5fb9356626970d8748b07535873e2668973fff6f5b67af36b156fdb7cdc42dfd711c3f66032dd982cb861ff2d5984cc0e60f363985ccb6bd7365fffb5bdbfee2ebd0b895566e4f897c57e4b2e27725cc365b32a9946cd9e4431f38e2c64e72b39192dd6f6736e515879ab42f9d1ac224d99d089a2260aa37ffe1d50f1990daee6b558bb5c5ba6dd170eb95dcc2ddb72eb965cfae7f729b97dd0ee81741babc1effff3708604cceb5f7bcacb5e2aee3758ba15caae2b6f8b755b42d756a1b4459becad63db12582f717a91bead7226b10e77423045344731260093ffff555706d56ee89747b7ddd1aab575cba2e2c2ee5898cad657b2ad944caceb6f2b9af4cac6d035f3fffac6563edd9749ab7383aeb372db805dc3369775cc3e72f39999bcfd67533c39e6d0c6c4b5f7ae2da368b2f855959b8c2b5d28c214d91d049a025ffffd636b25591860d65ee05701b81d666e0b914cdb62c72bf9cfce8ec5336bae0ce76ca73a5b27d935573fff59c8615642adb59ab995d6ee2975acdc64bb1958e3caee51f657915c7e6d0b3a7b0dd7c6b7f6559d0baed6766b90eb74130553487332610947fff0c39a64dce69d5aeb9bd396e6399acc4e66734599dcd0667f33db78cce6ddb6ebb74ccc6dcb6e3fff8624d6e665988980566eee796dcd0e756ae375fcf1e84f521a31dc567f342bb41d946c3f5edadddb9e8baeed5b29aec3b9d26c234da1d0c9a4261fffc2ba6df339ba43a42e9575ebb0557b2c196fcbae3ef2e7972cb8ecb72e9b10da1ebdf67fba4dd1fffdd0d0d999e5d8a6095c7bec5d36e2d9dacdbe79345fa5ecfee7ff71bb7ad0b6d2365fb11d7eeb9374ba93bba55be6e90ed74b308135e744269898aa61fffab8551ea8b55dac7567aae7572acfd682b435a6ad856c6b6d5b3adbd726b975e3af15786bc1fffae656d6b45593abc5586a9152fa8b53f69c94cba595266901467a2750d68394039f54f4677139fdc6691eeef5e59bb43bdd24c254da9d149a82634db7ffd7cb77999ad582e335a5cbbe62b3759b9cdde6f337db61cdfed7f37bb44dae6d6f6b5b59dac7ffe6bd5b45f3e62d2795cdbc4e6933fd9e5bdde703461a49d316e9f721b77d0bed17659b13d7d6b876bba94bc857aa6e50dd74bb09136e74626a8993fff5b89a6d68eb7974cba856e6ecf766bb2dd2eec3778bbd5deeec777dbc65e2ef1b78ebd25e8ef45fffaddcd4eb515bdbd35efea9377cbbf5da2e9f733b8c5c12dd76d2b5cda82d0f66eb2ad8f2c4760adc76982f1f5ca9bbc3c9d2ac274dd1d249b02679bcb09abcdfffb9a4dd6e6d738b9ae63b31998dcc965db31fb91cc86eab6bdbc1de06e9b751bbddde7ffe6bf34fae7de9576371abdede4f4039d6d0d67a3499a65d19eeaf725b79db06d1f65db15d7e6b8f77da92beb579e6f10f374cb0ad37a74c26d89abfff5e4b8356eb2f1795ba8de46b7d991cd2e69b34f9a9cd46c5b787bdcde16eb37b3bc5debef5b7abfffae75702f4f780abadf02fa99c2cf6687b46fa05d4ae91778fbaedc7edf36c7b4ad98ec635ffae6dede92af255e99bd42c1d30c284dc1d1c9ac265981fffeae977fcd1cc16f319c1ba7679f3af9dccf4ee573d7b93de26f77753bdadf96f637e1befdf75c766c7350ae8de53fff7becd567b7405a34d0de98752fbdeddfeeb7729b7bdb16d27661b17d7f6b977e3a48bebd5da60d07d712aed928a6d423187cabd1fffbcb65e73879d9ceee7ab3e39efcf867bb3e5a69d02680f4cda98d00698f58dac5d626b0f585fffaea6a66fb7a67d26e8d7439a06cf9e77b38b9accc9e5eb2b7948c97e45b1fb8e4c65e2cb133880df9eb2ef515eb9bdc325d34c294dc9d209ae266fffd70ab897649a8e76eed35bfce267633e99f5d0cef837bfc29e14709f7efc25e12708f845c21e1057b66c1fffaeae7daaef76abd5e8cb591a64d25e87f7e9be3de36ec7731b7fdb36d37669b1bd816ba7855a96be1d70e6ab0db739b00932272025788fab28e80fffcd9a6c56d4b69de06f0579abcbde72f557a9bd65fdafeb7f4bd8dfcafe37f0bf7dfbafdae9bfffcdf26755eebed5f06f5b79bbc35db6ea973bb8f5c26de16d7b5f5a96d19673b2d5906c5160fe136a6efe75d09b0c3c1cfec0e4ce9cb097624afffdf66b537dccd5d7073efa08bcce827795a1dd10efe77ebc10e07f03b81bc0ce05f02b813c08e03dc8bfff5c5ad25f12fbba07d1ce88359fa4ee15ea777f7be2de4eec372fb7edb2ed33667b1ad80eba3829a6bbfcd75a6cb0f4741b04934273025f893ab8dfffbcfcd4a6fb71fbd75e0ee3971bc16df7af8d82ac14e0a304f826c12e093047822c10e08303ffffae9cd526717f7bf05f16f5f79dbc25daeea5739b905c1eddd6d5b5e5a8ed15671b2c58fec4d60ddfb6b270575ec9bf4379d3cc2d4de1d2c9b4269fffcc257697e1abd693efc5a50d11e94b7f9c46d28f04b7f1c42e0af10387fc11e1770f3877c3ae1cb0aa6d17f8ae96a6bfff7c8d1b6833599a68e16704f7f5be1de46ebf72db7ddb26d2f665b19d806b9f887a53befd5e66110657132ed52886d323107c6baffffbdc3a72f9f7b5bda5f1ef657fcbd85f96fff7c9c216106ff783fc1f5feb07983bc1d60e7071fffaece0b1caf7fdbf4df2ef6779ebc2ddb2ea773ab90dc22ddf6d6b5eda92d17672b2cd902c4f60ee1f6b1f07b5ef9c0c319d3ec2e4e11d449c026ffffe003445830d07437f44fa6ac17e9b788bc78e3bf0f78ebc74e39f1cb8e3c70e37f1bb8dbc6ce35e0bbfff0e0bff6a72fd1961d1c684359dc48e16f05b7fbbe4de5eecb733b80db3ed3b66bb1cd81ebab8f3a70c22576e6d50f7744305d34c735262094ffff7cabe6557f41fa0dbe6e82f415c61e20f17f8bdc44e2e716f8b5c59e2c715f8adc55e2a714f8a55f2c19e117003aa2d2b7fff44bc7dd6a712f85fc19e006f9f79dbb5dce6e0f6d5b51d9c6c7f60daede3268fafa3562978c1f9c1eb9e4969af08961dafffb89e12f09684ac252127092848c24211f08e846c23211708a844c22210f086842c212107082840ba921ed0e3863c2c7fff07f833413606901b8013fa5fa0fb77cf3e15ed8f5379d3c85e10eef76b3af78bba58bf1d5ee6150987142edd28c6d523207cf53d831d535f434e5fffe196a7efc9c76e55f2ab953ca8e53f29b94bca4e51f28b943ca0e4ff27b93b7cefffe0cb449a6fbf3eb2b47bc7ce30712b863c18dffef9b79bbb4dcdee0b6d3b50d9bec7b60baece576a870815d89b3c3d5d0ec164d29cd0986252bdb600f06bfffd526a8fa27c63d5071eba1fd0ee86f433a17d0ae84f423a0fd06e82f413a07d02e80fffef6f834c016a974b3cb1d2071ff8cdc4de1a706f805be9de86edf73db85db66d4f675b21d846bbfa21acdc21d7ce7010c875030bd37c74d26e09aebe3382fffe8a39c7ad0e57f3834abcace23f3739b7cdae6cf3639afcd6e6af3539a7cd2e68f34399ffff9b27452bb5a6cd2a72c3475c7ee32f133867c1ae00efa379fbb6dceee136d7b52d9cec8360faeee6eeb4708d5f69c2c389d46c324e09d409be26ead57fff44da3be4c725f92dc95d1e724f925c91e48723f91dc8de46722f915c89e44721f90dc85e426b57fffd17ad5f37b4b5cb3d14f2078d1c4fe1b7077809bebde96ee7741b87db76d57679b23d856bc7935a41c23d7726d30f8744b06134e73626289534b6c33e664c1f995cc9e64731ffffcc5e62730f985cc1e6072ff97dcbde5e72ef975cb9e5c72df96dfff609f4474ddcdf98172b7929c7be317127861c17dff6f97799bb3dcd6e076d1b4fd9b6c77609aebe636b4b0915f09bfc371d3ac2c4dd9d289b2268fffe12b485a73d5ee8ff577abad5ceae356fab6d5aead3567ab2d58eac355faaed56eab3557aaad54eb63fffaa8bf569d34bba44d15e84b3f39e0ce3e6bb32b97ccb1e52b263918c7fe39b19b8b4c4de20b9cbabfc2757766d90fb74530653507372630957fff11588a43861f3111888443e21d10d886442e215109884441e20d105882440e20510188043fe1fdfff87d43921970b284cc2020cf04e81ac072006fea7e8bee1f3ef867b6bd51e76f22784bbc1daeebee8aeb5b0995f49c1c449d42c304df9d389ba26cad6ffff03981bc0d6066fcd817c0b6057029813c09604702180fc07603701980bc056027011807c0357df097836fffe012fd77d2bdcde82f0f76ebaadcf2e4770ab78db62d7f6a6b46d9d2cb7642b14d8439c3a57c0c569e66d0c572a2f8d2e4701248087ffffa71e7f6afb9f9ce2e7d73e79f1cf7e7b73d79e9cf3e7973c79e1cefe7773b79d9cebe7573a79d1ad3ffff44b4edce7e6772d7939c83e357147871c1fe036fb77a9bbbdd16e276e1b57d9f6c97619af3e806b070935df9b743f5d18c1b4d51ce4990257e8cffffa6136be9774b7a59d2be9574a7a51d27e937497a49d23e917487a41d1fe8f7477a39d1be8d4e1bfffd18e7df39b99bcb4e4df20b8d3c50e1bf07b80bbecde9eeeb743b88db7ed5b67bb24d85ebcba63abcc27d77a6db0fc745b069352738263895b51ffffd46ea33517a8ad44ea2350fa86d42ea13507a82d40ea034ffa7ed3ee9f34f7a7ad3ce9e34efad9d606a9ffffa75d2e690f455a11cfc677f38d9adcca65ef2c5949c98645f1fd8e5c6662cf135881e7fea3b03b5ac99dc329cb2be84bb9c1892a224e99752ba93fffea3f51ba8bd44ea1f50ba83d40e9ff4fba7bd3ce9df4eba73d38e9bf4dba6bd34e99ffffa5fd16e7ef393997cb2e4cf2038cfc4ee1af073807beade8eee373fb86db6ed53677b22d84ebc3a91ad7c26d7d670911375130c538074f26f09b7fff868c33e19b0cb864c31e18b0c3860c2fe17b0bb85cc2de16b0b3858c2be15b0ab854c29e14b0a3fffc2860df03d805bf65f4ef757a1bc45dbeead73db925c2ede56d9b605a9ed1d675b2e590ec55611ea5eb6b0d35f89c3c459d4ac344e19d489c2270
open Friedland.Binary.PivotSteps
def mask := geometric 7500 7750
def z0 : State := (groupRows 7500 62 (row 12 25 25 P) 125 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7500 mask 12 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7500 mask 12 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7500 mask 12 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7500 mask 12 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7500 mask 12 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7500 mask 12 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7500 mask 12 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7500 mask 12 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7500 mask 12 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7500 mask 12 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7500 mask 12 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7500 mask 12 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7500 mask 12 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7500 mask 12 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7500 mask 12 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7500 mask 12 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7500 mask 12 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7500 mask 12 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7500 mask 12 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7500 mask 12 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7500 mask 12 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7500 mask 12 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7500 mask 12 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7500 mask 12 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7500 mask 12 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7500 mask 12 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7500 mask 12 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7500 mask 12 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7500 mask 12 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7500 mask 12 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7500 mask 12 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7500 mask 12 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7500 mask 12 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7500 mask 12 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7500 mask 12 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7500 mask 12 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7500 mask 12 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7500 mask 12 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7500 mask 12 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7500 mask 12 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7500 mask 12 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7500 mask 12 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7500 mask 13 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7500 mask 13 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7500 mask 13 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7500 mask 13 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7500 mask 13 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7500 mask 13 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7500 mask 13 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7500 mask 13 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7500 mask 13 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7500 mask 13 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7500 mask 13 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7500 mask 13 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7500 mask 13 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7500 mask 13 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7500 mask 13 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7500 mask 13 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7500 mask 13 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7500 mask 13 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7500 mask 13 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7500 mask 13 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7500 mask 13 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7500 mask 13 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7500 mask 13 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7500 mask 13 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7500 mask 13 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7500 mask 13 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7500 mask 13 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7500 mask 13 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7500 mask 13 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7500 mask 13 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7500 mask 13 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7500 mask 13 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7500 mask 13 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7500 mask 13 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7500 mask 13 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7500 mask 13 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7500 mask 13 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7500 mask 13 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7500 mask 13 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7500 mask 13 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7500 mask 13 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7500 mask 13 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7500 mask 13 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7500 mask 13 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7500 mask 13 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7500 mask 13 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7500 mask 13 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7500 mask 13 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7500 mask 13 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7500 mask 13 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7500 mask 13 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7500 mask 13 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7500 mask 13 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7500 mask 13 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7500 mask 13 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7500 mask 13 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7500 mask 13 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7500 mask 13 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7500 mask 13 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7500 mask 13 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7500 mask 13 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7500 mask 13 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7500 mask 13 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7500 mask 13 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7500 mask 13 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7500 mask 13 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7500 mask 13 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7500 mask 13 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7500 mask 13 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7500 mask 13 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7500 mask 13 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7500 mask 13 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7500 mask 13 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7500 mask 13 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7500 mask 13 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7500 mask 13 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7500 mask 13 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7500 mask 13 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7500 mask 13 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7500 mask 13 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7500 mask 13 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7500 mask 13 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7500 mask 14 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7500 mask 14 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7500 mask 14 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7500 mask 14 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7500 mask 14 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7500 mask 14 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7500 mask 14 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7500 mask 14 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7500 mask 14 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7500 mask 14 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7500 mask 14 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7500 mask 14 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7500 mask 14 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7500 mask 14 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7500 mask 14 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7500 mask 14 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7500 mask 14 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7500 mask 14 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7500 mask 14 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7500 mask 14 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7500 mask 14 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7500 mask 14 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7500 mask 14 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7500 mask 14 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7500 mask 14 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7500 mask 14 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7500 mask 14 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7500 mask 14 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7500 mask 14 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7500 mask 14 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7500 mask 14 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7500 mask 14 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7500 mask 14 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7500 mask 14 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7500 mask 14 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7500 mask 14 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7500 mask 14 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7500 mask 14 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7500 mask 14 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7500 mask 14 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7500 mask 14 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7500 mask 14 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7500 mask 14 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7500 mask 14 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7500 mask 14 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7500 mask 14 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7500 mask 14 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7500 mask 14 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7500 mask 14 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7500 mask 14 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7500 mask 14 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7500 mask 14 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7500 mask 14 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7500 mask 14 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7500 mask 14 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7500 mask 14 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7500 mask 14 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7500 mask 14 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7500 mask 14 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7500 mask 14 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7500 mask 14 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7500 mask 14 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7500 mask 14 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7500 mask 14 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7500 mask 14 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7500 mask 14 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7500 mask 14 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7500 mask 14 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7500 mask 15 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7500 mask 15 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7500 mask 15 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7500 mask 15 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7500 mask 15 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7500 mask 15 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7500 mask 15 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7500 mask 15 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7500 mask 15 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7500 mask 15 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7500 mask 15 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7500 mask 15 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7500 mask 15 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7500 mask 15 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7500 mask 15 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7500 mask 15 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7500 mask 15 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7500 mask 15 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7500 mask 15 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7500 mask 15 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7500 mask 15 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7500 mask 15 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7500 mask 15 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7500 mask 15 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7500 mask 15 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7500 mask 15 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7500 mask 15 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7500 mask 15 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7500 mask 15 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7500 mask 15 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7500 mask 15 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7500 mask 15 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7500 mask 15 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7500 mask 15 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7500 mask 15 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7500 mask 15 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7500 mask 15 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7500 mask 15 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7500 mask 15 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7500 mask 15 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7500 mask 15 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7500 mask 15 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7500 mask 15 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7500 mask 15 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7500 mask 15 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7500 mask 15 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7500 mask 15 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7500 mask 15 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7500 mask 15 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7500 mask 15 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7500 mask 15 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7500 mask 15 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7500 mask 15 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7500 mask 15 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7500 mask 16 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7500 mask 16 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7500 mask 16 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7500 mask 16 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7500 mask 16 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7500 mask 16 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7500 mask 16 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7500 mask 16 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7500 mask 16 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7500 mask 16 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7500 mask 16 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7500 mask 16 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7500 mask 16 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7500 mask 16 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7500 mask 16 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7500 mask 16 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7500 mask 16 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7500 mask 16 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7500 mask 16 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7500 mask 16 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7500 mask 16 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7500 mask 16 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7500 mask 16 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7500 mask 16 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7500 mask 16 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7500 mask 16 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7500 mask 16 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7500 mask 16 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7500 mask 16 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7500 mask 16 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7500 mask 16 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7500 mask 16 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7500 mask 16 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7500 mask 16 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7500 mask 16 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7500 mask 16 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7500 mask 16 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7500 mask 16 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7500 mask 16 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7500 mask 16 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7500 mask 16 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7500 mask 16 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7500 mask 16 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7500 mask 16 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7500 mask 17 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7500 mask 17 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7500 mask 17 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7500 mask 17 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7500 mask 17 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7500 mask 17 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7500 mask 17 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7500 mask 17 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7500 mask 17 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7500 mask 17 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7500 mask 17 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7500 mask 17 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7500 mask 17 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7500 mask 17 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7500 mask 17 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7500 mask 17 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7500 mask 17 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7500 mask 17 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7500 mask 17 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7500 mask 17 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7500 mask 17 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7500 mask 17 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7500 mask 17 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7500 mask 17 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7500 mask 17 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7500 mask 17 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7500 mask 17 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7500 mask 17 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7500 mask 17 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7500 mask 17 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7500 mask 17 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7500 mask 17 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7500 mask 17 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7500 mask 17 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7500 mask 17 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7500 mask 17 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7500 mask 17 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7500 mask 17 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7500 mask 18 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7500 mask 18 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7500 mask 18 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7500 mask 18 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7500 mask 18 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7500 mask 18 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7500 mask 18 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7500 mask 18 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7500 mask 18 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7500 mask 18 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7500 mask 18 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7500 mask 18 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7500 mask 18 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7500 mask 18 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7500 mask 18 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7500 mask 18 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 7500 mask 18 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 7500 mask 18 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 7500 mask 18 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 7500 mask 18 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 7500 mask 18 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 7500 mask 18 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 7500 mask 18 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 7500 mask 18 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 7500 mask 18 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 7500 mask 18 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 7500 mask 18 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 7500 mask 18 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 7500 mask 18 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 7500 mask 18 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 7500 mask 18 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 7500 mask 18 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 7500 mask 19 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 7500 mask 19 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 7500 mask 19 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 7500 mask 19 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 7500 mask 19 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 7500 mask 19 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 7500 mask 19 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 7500 mask 19 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 7500 mask 19 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 7500 mask 19 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 7500 mask 19 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 7500 mask 19 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 7500 mask 19 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 7500 mask 19 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 7500 mask 19 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 7500 mask 19 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 7500 mask 19 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 7500 mask 19 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 7500 mask 19 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 7500 mask 19 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 7500 mask 19 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 7500 mask 19 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 7500 mask 19 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 7500 mask 19 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 7500 mask 19 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 7500 mask 19 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 7500 mask 20 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 7500 mask 20 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 7500 mask 20 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 7500 mask 20 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 7500 mask 20 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 7500 mask 20 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 7500 mask 20 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 7500 mask 20 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 7500 mask 20 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 7500 mask 20 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 7500 mask 20 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 7500 mask 20 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 7500 mask 20 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 7500 mask 20 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 7500 mask 20 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 7500 mask 20 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 7500 mask 20 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 7500 mask 20 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 7500 mask 20 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 7500 mask 20 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 7500 mask 20 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 7500 mask 20 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 7500 mask 20 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 7500 mask 20 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 7500 mask 21 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 7500 mask 21 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 7500 mask 21 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 7500 mask 21 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 7500 mask 21 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 7500 mask 21 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 7500 mask 21 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 7500 mask 21 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 7500 mask 21 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 7500 mask 21 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 7500 mask 21 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 7500 mask 21 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 7500 mask 21 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 7500 mask 21 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 7500 mask 21 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 7500 mask 21 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 7500 mask 21 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 7500 mask 21 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 7500 mask 21 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 7500 mask 21 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 7500 mask 22 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 7500 mask 22 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 7500 mask 22 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 7500 mask 22 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 7500 mask 22 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 7500 mask 22 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 7500 mask 22 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 7500 mask 22 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 7500 mask 22 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 7500 mask 22 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 7500 mask 22 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 7500 mask 22 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 7500 mask 22 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 7500 mask 22 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 7500 mask 22 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 7500 mask 22 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 7500 mask 22 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 7500 mask 22 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 7500 mask 23 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 7500 mask 23 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 7500 mask 23 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 7500 mask 23 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 7500 mask 23 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 7500 mask 23 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 7500 mask 23 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 7500 mask 23 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 7500 mask 23 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 7500 mask 23 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 7500 mask 23 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 7500 mask 23 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 7500 mask 23 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 7500 mask 23 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 7500 mask 23 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 7500 mask 23 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 7500 mask 24 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 7500 mask 24 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 7500 mask 24 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 7500 mask 24 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 7500 mask 24 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 7500 mask 24 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 7500 mask 24 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 7500 mask 24 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 7500 mask 24 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 7500 mask 24 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 7500 mask 24 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 7500 mask 24 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 7500 mask 25 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 7500 mask 25 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 7500 mask 25 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 7500 mask 25 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 7500 mask 25 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 7500 mask 25 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 7500 mask 25 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 7500 mask 25 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 7500 mask 25 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 7500 mask 25 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 7500 mask 25 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 7500 mask 25 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 7500 mask 26 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 7500 mask 26 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 7500 mask 26 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 7500 mask 26 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 7500 mask 26 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 7500 mask 26 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 7500 mask 26 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 7500 mask 26 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 7500 mask 26 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 7500 mask 26 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 7500 mask 26 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 7500 mask 26 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 7500 mask 27 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 7500 mask 27 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 7500 mask 27 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 7500 mask 27 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 7500 mask 27 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 7500 mask 27 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 7500 mask 27 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 7500 mask 27 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 7500 mask 27 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 7500 mask 27 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 7500 mask 28 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 7500 mask 28 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 7500 mask 28 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 7500 mask 28 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 7500 mask 28 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 7500 mask 28 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 7500 mask 28 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 7500 mask 28 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 7500 mask 29 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 7500 mask 29 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 7500 mask 29 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 7500 mask 29 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 7500 mask 29 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 7500 mask 29 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 7500 mask 29 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 7500 mask 29 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 7500 mask 30 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 7500 mask 30 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 7500 mask 30 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 7500 mask 30 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 7500 mask 30 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 7500 mask 30 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 7500 mask 31 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 7500 mask 31 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 7500 mask 31 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 7500 mask 31 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 7500 mask 31 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 7500 mask 31 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 7500 mask 32 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 7500 mask 32 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 7500 mask 32 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 7500 mask 32 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 7500 mask 32 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 7500 mask 32 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 7500 mask 33 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 7500 mask 33 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 7500 mask 33 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 7500 mask 33 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 7500 mask 33 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 7500 mask 33 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 7500 mask 34 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 7500 mask 34 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 7500 mask 34 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 7500 mask 34 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 7500 mask 35 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 7500 mask 35 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 7500 mask 35 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 7500 mask 35 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 7500 mask 35 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 7500 mask 35 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 7500 mask 36 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 7500 mask 36 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 7500 mask 36 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 7500 mask 36 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 7500 mask 37 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 7500 mask 37 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 7500 mask 37 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 7500 mask 37 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 7500 mask 38 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 7500 mask 38 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 7500 mask 39 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 7500 mask 39 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 7500 mask 39 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 7500 mask 39 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 7500 mask 40 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 7500 mask 40 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 7500 mask 41 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 7500 mask 41 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 7500 mask 41 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 7500 mask 41 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 7500 mask 42 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 7500 mask 42 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 7500 mask 43 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 7500 mask 43 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 7500 mask 44 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 7500 mask 44 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 7500 mask 45 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 7500 mask 45 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 7500 mask 46 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 7500 mask 46 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 7500 mask 47 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 7500 mask 47 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 7500 mask 48 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 7500 mask 48 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 7500 mask 49 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 7500 mask 49 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 7500 mask 50 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 7500 mask 50 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 7500 mask 51 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 7500 mask 51 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 7500 mask 53 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 7500 mask 53 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 7500 mask 54 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 7500 mask 54 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 7500 mask 56 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 7500 mask 56 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 7500 mask 58 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 7500 mask 58 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 7500 mask 60 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 7500 mask 60 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 7500 mask 63 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 7500 mask 63 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 7500 mask 65 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 7500 mask 65 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 7500 mask 68 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 7500 mask 68 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 7500 mask 72 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 7500 mask 72 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 7500 mask 76 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 7500 mask 76 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 7500 mask 81 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 7500 mask 81 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 7500 mask 86 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 7500 mask 86 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 7500 mask 94 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 7500 mask 94 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 7500 mask 103 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 7500 mask 103 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 7500 mask 116 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 7500 mask 116 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 7500 mask 134 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 7500 mask 134 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 7500 mask 165 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 7500 mask 165 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 7500 mask 229 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 7500 mask 229 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 7500 mask 194 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 7500 mask 194 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7500 mask 1 z319 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 12 25 25 125 P 7749 ops=true :=
  PivotSteps.verify_of_pass 12 25 25 125 P 7749 ops (by decide) (by decide)
    (PivotSteps.append 7500 mask 12 7737 z0 z1 step0 (PivotSteps.append 7500 mask 12 7725 z1 z2 step1 (PivotSteps.append 7500 mask 12 7713 z2 z3 step2 (PivotSteps.append 7500 mask 12 7701 z3 z4 step3 (PivotSteps.append 7500 mask 12 7689 z4 z5 step4 (PivotSteps.append 7500 mask 12 7677 z5 z6 step5 (PivotSteps.append 7500 mask 12 7665 z6 z7 step6 (PivotSteps.append 7500 mask 12 7653 z7 z8 step7 (PivotSteps.append 7500 mask 12 7641 z8 z9 step8 (PivotSteps.append 7500 mask 12 7629 z9 z10 step9 (PivotSteps.append 7500 mask 12 7617 z10 z11 step10 (PivotSteps.append 7500 mask 12 7605 z11 z12 step11 (PivotSteps.append 7500 mask 12 7593 z12 z13 step12 (PivotSteps.append 7500 mask 12 7581 z13 z14 step13 (PivotSteps.append 7500 mask 12 7569 z14 z15 step14 (PivotSteps.append 7500 mask 12 7557 z15 z16 step15 (PivotSteps.append 7500 mask 12 7545 z16 z17 step16 (PivotSteps.append 7500 mask 12 7533 z17 z18 step17 (PivotSteps.append 7500 mask 12 7521 z18 z19 step18 (PivotSteps.append 7500 mask 12 7509 z19 z20 step19 (PivotSteps.append 7500 mask 12 7497 z20 z21 step20 (PivotSteps.append 7500 mask 13 7484 z21 z22 step21 (PivotSteps.append 7500 mask 13 7471 z22 z23 step22 (PivotSteps.append 7500 mask 13 7458 z23 z24 step23 (PivotSteps.append 7500 mask 13 7445 z24 z25 step24 (PivotSteps.append 7500 mask 13 7432 z25 z26 step25 (PivotSteps.append 7500 mask 13 7419 z26 z27 step26 (PivotSteps.append 7500 mask 13 7406 z27 z28 step27 (PivotSteps.append 7500 mask 13 7393 z28 z29 step28 (PivotSteps.append 7500 mask 13 7380 z29 z30 step29 (PivotSteps.append 7500 mask 13 7367 z30 z31 step30 (PivotSteps.append 7500 mask 13 7354 z31 z32 step31 (PivotSteps.append 7500 mask 13 7341 z32 z33 step32 (PivotSteps.append 7500 mask 13 7328 z33 z34 step33 (PivotSteps.append 7500 mask 13 7315 z34 z35 step34 (PivotSteps.append 7500 mask 13 7302 z35 z36 step35 (PivotSteps.append 7500 mask 13 7289 z36 z37 step36 (PivotSteps.append 7500 mask 13 7276 z37 z38 step37 (PivotSteps.append 7500 mask 13 7263 z38 z39 step38 (PivotSteps.append 7500 mask 13 7250 z39 z40 step39 (PivotSteps.append 7500 mask 13 7237 z40 z41 step40 (PivotSteps.append 7500 mask 13 7224 z41 z42 step41 (PivotSteps.append 7500 mask 13 7211 z42 z43 step42 (PivotSteps.append 7500 mask 13 7198 z43 z44 step43 (PivotSteps.append 7500 mask 13 7185 z44 z45 step44 (PivotSteps.append 7500 mask 13 7172 z45 z46 step45 (PivotSteps.append 7500 mask 13 7159 z46 z47 step46 (PivotSteps.append 7500 mask 13 7146 z47 z48 step47 (PivotSteps.append 7500 mask 13 7133 z48 z49 step48 (PivotSteps.append 7500 mask 13 7120 z49 z50 step49 (PivotSteps.append 7500 mask 13 7107 z50 z51 step50 (PivotSteps.append 7500 mask 13 7094 z51 z52 step51 (PivotSteps.append 7500 mask 13 7081 z52 z53 step52 (PivotSteps.append 7500 mask 13 7068 z53 z54 step53 (PivotSteps.append 7500 mask 13 7055 z54 z55 step54 (PivotSteps.append 7500 mask 13 7042 z55 z56 step55 (PivotSteps.append 7500 mask 13 7029 z56 z57 step56 (PivotSteps.append 7500 mask 13 7016 z57 z58 step57 (PivotSteps.append 7500 mask 13 7003 z58 z59 step58 (PivotSteps.append 7500 mask 13 6990 z59 z60 step59 (PivotSteps.append 7500 mask 13 6977 z60 z61 step60 (PivotSteps.append 7500 mask 13 6964 z61 z62 step61 (PivotSteps.append 7500 mask 14 6950 z62 z63 step62 (PivotSteps.append 7500 mask 14 6936 z63 z64 step63 (PivotSteps.append 7500 mask 14 6922 z64 z65 step64 (PivotSteps.append 7500 mask 14 6908 z65 z66 step65 (PivotSteps.append 7500 mask 14 6894 z66 z67 step66 (PivotSteps.append 7500 mask 14 6880 z67 z68 step67 (PivotSteps.append 7500 mask 14 6866 z68 z69 step68 (PivotSteps.append 7500 mask 14 6852 z69 z70 step69 (PivotSteps.append 7500 mask 14 6838 z70 z71 step70 (PivotSteps.append 7500 mask 14 6824 z71 z72 step71 (PivotSteps.append 7500 mask 14 6810 z72 z73 step72 (PivotSteps.append 7500 mask 14 6796 z73 z74 step73 (PivotSteps.append 7500 mask 14 6782 z74 z75 step74 (PivotSteps.append 7500 mask 14 6768 z75 z76 step75 (PivotSteps.append 7500 mask 14 6754 z76 z77 step76 (PivotSteps.append 7500 mask 14 6740 z77 z78 step77 (PivotSteps.append 7500 mask 14 6726 z78 z79 step78 (PivotSteps.append 7500 mask 14 6712 z79 z80 step79 (PivotSteps.append 7500 mask 14 6698 z80 z81 step80 (PivotSteps.append 7500 mask 14 6684 z81 z82 step81 (PivotSteps.append 7500 mask 14 6670 z82 z83 step82 (PivotSteps.append 7500 mask 14 6656 z83 z84 step83 (PivotSteps.append 7500 mask 14 6642 z84 z85 step84 (PivotSteps.append 7500 mask 14 6628 z85 z86 step85 (PivotSteps.append 7500 mask 14 6614 z86 z87 step86 (PivotSteps.append 7500 mask 14 6600 z87 z88 step87 (PivotSteps.append 7500 mask 14 6586 z88 z89 step88 (PivotSteps.append 7500 mask 14 6572 z89 z90 step89 (PivotSteps.append 7500 mask 14 6558 z90 z91 step90 (PivotSteps.append 7500 mask 14 6544 z91 z92 step91 (PivotSteps.append 7500 mask 14 6530 z92 z93 step92 (PivotSteps.append 7500 mask 14 6516 z93 z94 step93 (PivotSteps.append 7500 mask 14 6502 z94 z95 step94 (PivotSteps.append 7500 mask 14 6488 z95 z96 step95 (PivotSteps.append 7500 mask 15 6473 z96 z97 step96 (PivotSteps.append 7500 mask 15 6458 z97 z98 step97 (PivotSteps.append 7500 mask 15 6443 z98 z99 step98 (PivotSteps.append 7500 mask 15 6428 z99 z100 step99 (PivotSteps.append 7500 mask 15 6413 z100 z101 step100 (PivotSteps.append 7500 mask 15 6398 z101 z102 step101 (PivotSteps.append 7500 mask 15 6383 z102 z103 step102 (PivotSteps.append 7500 mask 15 6368 z103 z104 step103 (PivotSteps.append 7500 mask 15 6353 z104 z105 step104 (PivotSteps.append 7500 mask 15 6338 z105 z106 step105 (PivotSteps.append 7500 mask 15 6323 z106 z107 step106 (PivotSteps.append 7500 mask 15 6308 z107 z108 step107 (PivotSteps.append 7500 mask 15 6293 z108 z109 step108 (PivotSteps.append 7500 mask 15 6278 z109 z110 step109 (PivotSteps.append 7500 mask 15 6263 z110 z111 step110 (PivotSteps.append 7500 mask 15 6248 z111 z112 step111 (PivotSteps.append 7500 mask 15 6233 z112 z113 step112 (PivotSteps.append 7500 mask 15 6218 z113 z114 step113 (PivotSteps.append 7500 mask 15 6203 z114 z115 step114 (PivotSteps.append 7500 mask 15 6188 z115 z116 step115 (PivotSteps.append 7500 mask 15 6173 z116 z117 step116 (PivotSteps.append 7500 mask 15 6158 z117 z118 step117 (PivotSteps.append 7500 mask 15 6143 z118 z119 step118 (PivotSteps.append 7500 mask 15 6128 z119 z120 step119 (PivotSteps.append 7500 mask 15 6113 z120 z121 step120 (PivotSteps.append 7500 mask 15 6098 z121 z122 step121 (PivotSteps.append 7500 mask 15 6083 z122 z123 step122 (PivotSteps.append 7500 mask 16 6067 z123 z124 step123 (PivotSteps.append 7500 mask 16 6051 z124 z125 step124 (PivotSteps.append 7500 mask 16 6035 z125 z126 step125 (PivotSteps.append 7500 mask 16 6019 z126 z127 step126 (PivotSteps.append 7500 mask 16 6003 z127 z128 step127 (PivotSteps.append 7500 mask 16 5987 z128 z129 step128 (PivotSteps.append 7500 mask 16 5971 z129 z130 step129 (PivotSteps.append 7500 mask 16 5955 z130 z131 step130 (PivotSteps.append 7500 mask 16 5939 z131 z132 step131 (PivotSteps.append 7500 mask 16 5923 z132 z133 step132 (PivotSteps.append 7500 mask 16 5907 z133 z134 step133 (PivotSteps.append 7500 mask 16 5891 z134 z135 step134 (PivotSteps.append 7500 mask 16 5875 z135 z136 step135 (PivotSteps.append 7500 mask 16 5859 z136 z137 step136 (PivotSteps.append 7500 mask 16 5843 z137 z138 step137 (PivotSteps.append 7500 mask 16 5827 z138 z139 step138 (PivotSteps.append 7500 mask 16 5811 z139 z140 step139 (PivotSteps.append 7500 mask 16 5795 z140 z141 step140 (PivotSteps.append 7500 mask 16 5779 z141 z142 step141 (PivotSteps.append 7500 mask 16 5763 z142 z143 step142 (PivotSteps.append 7500 mask 16 5747 z143 z144 step143 (PivotSteps.append 7500 mask 16 5731 z144 z145 step144 (PivotSteps.append 7500 mask 17 5714 z145 z146 step145 (PivotSteps.append 7500 mask 17 5697 z146 z147 step146 (PivotSteps.append 7500 mask 17 5680 z147 z148 step147 (PivotSteps.append 7500 mask 17 5663 z148 z149 step148 (PivotSteps.append 7500 mask 17 5646 z149 z150 step149 (PivotSteps.append 7500 mask 17 5629 z150 z151 step150 (PivotSteps.append 7500 mask 17 5612 z151 z152 step151 (PivotSteps.append 7500 mask 17 5595 z152 z153 step152 (PivotSteps.append 7500 mask 17 5578 z153 z154 step153 (PivotSteps.append 7500 mask 17 5561 z154 z155 step154 (PivotSteps.append 7500 mask 17 5544 z155 z156 step155 (PivotSteps.append 7500 mask 17 5527 z156 z157 step156 (PivotSteps.append 7500 mask 17 5510 z157 z158 step157 (PivotSteps.append 7500 mask 17 5493 z158 z159 step158 (PivotSteps.append 7500 mask 17 5476 z159 z160 step159 (PivotSteps.append 7500 mask 17 5459 z160 z161 step160 (PivotSteps.append 7500 mask 17 5442 z161 z162 step161 (PivotSteps.append 7500 mask 17 5425 z162 z163 step162 (PivotSteps.append 7500 mask 17 5408 z163 z164 step163 (PivotSteps.append 7500 mask 18 5390 z164 z165 step164 (PivotSteps.append 7500 mask 18 5372 z165 z166 step165 (PivotSteps.append 7500 mask 18 5354 z166 z167 step166 (PivotSteps.append 7500 mask 18 5336 z167 z168 step167 (PivotSteps.append 7500 mask 18 5318 z168 z169 step168 (PivotSteps.append 7500 mask 18 5300 z169 z170 step169 (PivotSteps.append 7500 mask 18 5282 z170 z171 step170 (PivotSteps.append 7500 mask 18 5264 z171 z172 step171 (PivotSteps.append 7500 mask 18 5246 z172 z173 step172 (PivotSteps.append 7500 mask 18 5228 z173 z174 step173 (PivotSteps.append 7500 mask 18 5210 z174 z175 step174 (PivotSteps.append 7500 mask 18 5192 z175 z176 step175 (PivotSteps.append 7500 mask 18 5174 z176 z177 step176 (PivotSteps.append 7500 mask 18 5156 z177 z178 step177 (PivotSteps.append 7500 mask 18 5138 z178 z179 step178 (PivotSteps.append 7500 mask 18 5120 z179 z180 step179 (PivotSteps.append 7500 mask 19 5101 z180 z181 step180 (PivotSteps.append 7500 mask 19 5082 z181 z182 step181 (PivotSteps.append 7500 mask 19 5063 z182 z183 step182 (PivotSteps.append 7500 mask 19 5044 z183 z184 step183 (PivotSteps.append 7500 mask 19 5025 z184 z185 step184 (PivotSteps.append 7500 mask 19 5006 z185 z186 step185 (PivotSteps.append 7500 mask 19 4987 z186 z187 step186 (PivotSteps.append 7500 mask 19 4968 z187 z188 step187 (PivotSteps.append 7500 mask 19 4949 z188 z189 step188 (PivotSteps.append 7500 mask 19 4930 z189 z190 step189 (PivotSteps.append 7500 mask 19 4911 z190 z191 step190 (PivotSteps.append 7500 mask 19 4892 z191 z192 step191 (PivotSteps.append 7500 mask 19 4873 z192 z193 step192 (PivotSteps.append 7500 mask 20 4853 z193 z194 step193 (PivotSteps.append 7500 mask 20 4833 z194 z195 step194 (PivotSteps.append 7500 mask 20 4813 z195 z196 step195 (PivotSteps.append 7500 mask 20 4793 z196 z197 step196 (PivotSteps.append 7500 mask 20 4773 z197 z198 step197 (PivotSteps.append 7500 mask 20 4753 z198 z199 step198 (PivotSteps.append 7500 mask 20 4733 z199 z200 step199 (PivotSteps.append 7500 mask 20 4713 z200 z201 step200 (PivotSteps.append 7500 mask 20 4693 z201 z202 step201 (PivotSteps.append 7500 mask 20 4673 z202 z203 step202 (PivotSteps.append 7500 mask 20 4653 z203 z204 step203 (PivotSteps.append 7500 mask 20 4633 z204 z205 step204 (PivotSteps.append 7500 mask 21 4612 z205 z206 step205 (PivotSteps.append 7500 mask 21 4591 z206 z207 step206 (PivotSteps.append 7500 mask 21 4570 z207 z208 step207 (PivotSteps.append 7500 mask 21 4549 z208 z209 step208 (PivotSteps.append 7500 mask 21 4528 z209 z210 step209 (PivotSteps.append 7500 mask 21 4507 z210 z211 step210 (PivotSteps.append 7500 mask 21 4486 z211 z212 step211 (PivotSteps.append 7500 mask 21 4465 z212 z213 step212 (PivotSteps.append 7500 mask 21 4444 z213 z214 step213 (PivotSteps.append 7500 mask 21 4423 z214 z215 step214 (PivotSteps.append 7500 mask 22 4401 z215 z216 step215 (PivotSteps.append 7500 mask 22 4379 z216 z217 step216 (PivotSteps.append 7500 mask 22 4357 z217 z218 step217 (PivotSteps.append 7500 mask 22 4335 z218 z219 step218 (PivotSteps.append 7500 mask 22 4313 z219 z220 step219 (PivotSteps.append 7500 mask 22 4291 z220 z221 step220 (PivotSteps.append 7500 mask 22 4269 z221 z222 step221 (PivotSteps.append 7500 mask 22 4247 z222 z223 step222 (PivotSteps.append 7500 mask 22 4225 z223 z224 step223 (PivotSteps.append 7500 mask 23 4202 z224 z225 step224 (PivotSteps.append 7500 mask 23 4179 z225 z226 step225 (PivotSteps.append 7500 mask 23 4156 z226 z227 step226 (PivotSteps.append 7500 mask 23 4133 z227 z228 step227 (PivotSteps.append 7500 mask 23 4110 z228 z229 step228 (PivotSteps.append 7500 mask 23 4087 z229 z230 step229 (PivotSteps.append 7500 mask 23 4064 z230 z231 step230 (PivotSteps.append 7500 mask 23 4041 z231 z232 step231 (PivotSteps.append 7500 mask 24 4017 z232 z233 step232 (PivotSteps.append 7500 mask 24 3993 z233 z234 step233 (PivotSteps.append 7500 mask 24 3969 z234 z235 step234 (PivotSteps.append 7500 mask 24 3945 z235 z236 step235 (PivotSteps.append 7500 mask 24 3921 z236 z237 step236 (PivotSteps.append 7500 mask 24 3897 z237 z238 step237 (PivotSteps.append 7500 mask 25 3872 z238 z239 step238 (PivotSteps.append 7500 mask 25 3847 z239 z240 step239 (PivotSteps.append 7500 mask 25 3822 z240 z241 step240 (PivotSteps.append 7500 mask 25 3797 z241 z242 step241 (PivotSteps.append 7500 mask 25 3772 z242 z243 step242 (PivotSteps.append 7500 mask 25 3747 z243 z244 step243 (PivotSteps.append 7500 mask 26 3721 z244 z245 step244 (PivotSteps.append 7500 mask 26 3695 z245 z246 step245 (PivotSteps.append 7500 mask 26 3669 z246 z247 step246 (PivotSteps.append 7500 mask 26 3643 z247 z248 step247 (PivotSteps.append 7500 mask 26 3617 z248 z249 step248 (PivotSteps.append 7500 mask 26 3591 z249 z250 step249 (PivotSteps.append 7500 mask 27 3564 z250 z251 step250 (PivotSteps.append 7500 mask 27 3537 z251 z252 step251 (PivotSteps.append 7500 mask 27 3510 z252 z253 step252 (PivotSteps.append 7500 mask 27 3483 z253 z254 step253 (PivotSteps.append 7500 mask 27 3456 z254 z255 step254 (PivotSteps.append 7500 mask 28 3428 z255 z256 step255 (PivotSteps.append 7500 mask 28 3400 z256 z257 step256 (PivotSteps.append 7500 mask 28 3372 z257 z258 step257 (PivotSteps.append 7500 mask 28 3344 z258 z259 step258 (PivotSteps.append 7500 mask 29 3315 z259 z260 step259 (PivotSteps.append 7500 mask 29 3286 z260 z261 step260 (PivotSteps.append 7500 mask 29 3257 z261 z262 step261 (PivotSteps.append 7500 mask 29 3228 z262 z263 step262 (PivotSteps.append 7500 mask 30 3198 z263 z264 step263 (PivotSteps.append 7500 mask 30 3168 z264 z265 step264 (PivotSteps.append 7500 mask 30 3138 z265 z266 step265 (PivotSteps.append 7500 mask 31 3107 z266 z267 step266 (PivotSteps.append 7500 mask 31 3076 z267 z268 step267 (PivotSteps.append 7500 mask 31 3045 z268 z269 step268 (PivotSteps.append 7500 mask 32 3013 z269 z270 step269 (PivotSteps.append 7500 mask 32 2981 z270 z271 step270 (PivotSteps.append 7500 mask 32 2949 z271 z272 step271 (PivotSteps.append 7500 mask 33 2916 z272 z273 step272 (PivotSteps.append 7500 mask 33 2883 z273 z274 step273 (PivotSteps.append 7500 mask 33 2850 z274 z275 step274 (PivotSteps.append 7500 mask 34 2816 z275 z276 step275 (PivotSteps.append 7500 mask 34 2782 z276 z277 step276 (PivotSteps.append 7500 mask 35 2747 z277 z278 step277 (PivotSteps.append 7500 mask 35 2712 z278 z279 step278 (PivotSteps.append 7500 mask 35 2677 z279 z280 step279 (PivotSteps.append 7500 mask 36 2641 z280 z281 step280 (PivotSteps.append 7500 mask 36 2605 z281 z282 step281 (PivotSteps.append 7500 mask 37 2568 z282 z283 step282 (PivotSteps.append 7500 mask 37 2531 z283 z284 step283 (PivotSteps.append 7500 mask 38 2493 z284 z285 step284 (PivotSteps.append 7500 mask 39 2454 z285 z286 step285 (PivotSteps.append 7500 mask 39 2415 z286 z287 step286 (PivotSteps.append 7500 mask 40 2375 z287 z288 step287 (PivotSteps.append 7500 mask 41 2334 z288 z289 step288 (PivotSteps.append 7500 mask 41 2293 z289 z290 step289 (PivotSteps.append 7500 mask 42 2251 z290 z291 step290 (PivotSteps.append 7500 mask 43 2208 z291 z292 step291 (PivotSteps.append 7500 mask 44 2164 z292 z293 step292 (PivotSteps.append 7500 mask 45 2119 z293 z294 step293 (PivotSteps.append 7500 mask 46 2073 z294 z295 step294 (PivotSteps.append 7500 mask 47 2026 z295 z296 step295 (PivotSteps.append 7500 mask 48 1978 z296 z297 step296 (PivotSteps.append 7500 mask 49 1929 z297 z298 step297 (PivotSteps.append 7500 mask 50 1879 z298 z299 step298 (PivotSteps.append 7500 mask 51 1828 z299 z300 step299 (PivotSteps.append 7500 mask 53 1775 z300 z301 step300 (PivotSteps.append 7500 mask 54 1721 z301 z302 step301 (PivotSteps.append 7500 mask 56 1665 z302 z303 step302 (PivotSteps.append 7500 mask 58 1607 z303 z304 step303 (PivotSteps.append 7500 mask 60 1547 z304 z305 step304 (PivotSteps.append 7500 mask 63 1484 z305 z306 step305 (PivotSteps.append 7500 mask 65 1419 z306 z307 step306 (PivotSteps.append 7500 mask 68 1351 z307 z308 step307 (PivotSteps.append 7500 mask 72 1279 z308 z309 step308 (PivotSteps.append 7500 mask 76 1203 z309 z310 step309 (PivotSteps.append 7500 mask 81 1122 z310 z311 step310 (PivotSteps.append 7500 mask 86 1036 z311 z312 step311 (PivotSteps.append 7500 mask 94 942 z312 z313 step312 (PivotSteps.append 7500 mask 103 839 z313 z314 step313 (PivotSteps.append 7500 mask 116 723 z314 z315 step314 (PivotSteps.append 7500 mask 134 589 z315 z316 step315 (PivotSteps.append 7500 mask 165 424 z316 z317 step316 (PivotSteps.append 7500 mask 229 195 z317 z318 step317 (PivotSteps.append 7500 mask 194 1 z318 z319 step318 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7500

namespace Friedland.Binary.Ex6877
def P : Array Point := #[(6918,3231672,6358183),(7293,3528011,339608),(2122,8098907,4288884),(3981,3396834,7702708),(6421,6961311,2544372),(7929,3997986,3003536),(4780,7479792,7617804),(1790,4233621,1168313),(2309,1172273,6340146),(777,5187256,6705875),(2053,8281731,7631505),(4363,8244203,5915414),(6638,5049121,7567917),(1204,2601707,828487),(5979,618597,7540003),(6968,5737674,2769896),(3868,4696058,844743),(2899,3642098,2652451),(5005,5372261,7658892),(1676,8108482,4634905),(3908,3713582,7258746),(4271,2185168,522440),(6595,7704642,4602824),(7504,117791,782422),(5896,7047196,3345575),(5819,6919302,6585458),(5474,5245110,9587),(5013,4140432,6946299),(7108,2794541,2046073),(5983,2728012,5902582),(7131,528351,1602787),(7513,4760626,1859788),(1955,6738947,8116316),(1168,6737558,4554930),(3670,765175,674829),(8137,2684813,7340765),(4162,8371593,7825178),(4009,914844,2528719),(4516,2441846,5927067),(1023,4592268,2791314),(6673,7736392,4532228),(1665,8085264,6706081),(4942,4590499,4929290),(2357,3732839,768666),(4885,6693565,3228785),(2598,4828911,2030943),(2379,1542403,1588730),(6730,1566401,276593),(5020,8231739,5508459),(2131,3997432,579530),(736,5693550,6355243),(1067,7354883,1254520),(7565,324149,7067069),(658,7534423,5866345),(7562,6957184,4534881),(5600,3282430,7028523),(5778,4400446,2312187),(4275,6808436,1975532),(6959,1805240,7508132),(5567,4947611,6922811),(7781,3518378,4862835),(2255,3779598,4132693),(5409,5378749,8357217),(5737,7691861,8241476),(6499,2997817,690995),(2657,5140398,967624),(3985,4924740,5286060),(2747,7089025,1597014),(1991,135972,6136177),(2221,982594,5916764),(1807,3121068,6665446),(1397,2789516,3574648),(6684,521709,843958),(6416,1227744,7174967),(5716,1835206,379451),(6694,4813938,5320109),(7455,7856097,4481178),(4933,5709196,620731),(219,1043910,5326766),(1545,5086336,6963268),(4719,1004079,3281703),(750,3104959,6994795),(8033,973466,305279),(4961,181501,1632348),(7873,8142754,1551658),(5883,1039308,4020104),(1726,6099821,6717150),(501,7859867,5698778),(187,4565378,3570350),(5084,851446,7012060),(2130,587239,1852451),(590,5426807,2525488),(2870,3658009,1512617),(501,4224810,3918581),(323,5003679,846589),(5729,8289918,3282263),(1634,2182156,3007780),(7409,6137092,3944460),(6868,7569077,7704786),(4668,1421237,5852708),(5511,1706367,8108000),(6287,486967,6615662),(5540,1327151,7091936),(1327,2871526,4441552),(2054,983253,5006250),(7549,3710400,5583507),(1433,110762,3956281),(5582,3438536,7550570),(4663,7338394,4266448),(7517,2612599,5443649),(2926,3260168,7026812),(5388,2104976,1286920),(4593,5795042,104324),(3752,6220777,663320),(2752,6199317,383330),(4460,2356219,1131100),(1968,6393518,7995429),(3948,2954683,5118189),(2359,5648918,3013199),(4836,7943222,7482165),(5192,7161979,5209971)]
def ops : ℕ := 0x10007ffe003fff801000a007004801801a00b005003c010010006004401c012009805002a01600c006402e01c00d806803a02100f007c040022012008c04a027fff809805202801780a805802d01580c006203201a00b806603c01b00e806a03801b80e4077fff01e80fc08803e021811c0840400228104090049025811809404c027814409a05002a01380a605202b81540ac05a02c01640b805d02d81780c005ffff818c0c4061032819c0cc06803481ac0d806e03201bc0d407003681c80e207303a01d7ffe07703c01e40ec07a03e01f80f608003f820810607d040822410a087044023010808d043022812208b047023c12609004a025412409604c025fffe09a04f026413809b05082741400a3052028813e0a5054029815a0aa05382ac1600a905702b3ffe0af05902c41680b605a82cc1700b705d82e817c0b905f82f01800c505e832418e0c106103101960c306303201940cc067034019a0cf0697ffc1a20d506c03501ae0d306b03681b80d906f836c1ba0e207083781c00e7072838c1d20e4fff83981d40e807583b81da0ec07783c01e40f507883d81ee0f407c03ec1e60f907d03f01fa0fe080041820210207f84102061050838424210111087042bffe10d085843021e1100890458230114089845423411e08c846c23811708e8480244127fff847c24a12a090848c24812609584a025a12c09704a425e13009884cc26813209c04d827213509e04dc27613d09d04fc27c1420a0050c2821450a2052028dfff0a385302961490a705342941510a8053c2a81530a905582aa1570ad0563ffe15b0ac85702ba15e0b1857c2c01620b285842c816a0b305a02da1690b885ac2e01670b605bc2dc1720ba05d42ec1730bb85e42f017b0be05f82fa17f0bd7ffc3001820c206203021870c4862c3141860c6863031c18f0c806443261920ca7ffc32a1980cc865c3341960ce067833e1a0109084c42c214108885443221710d086043621c112087444421f10f089444022111188a044c2290d0889c45422f11588b4459fff11a88b846223011908cc46c23411c08e447423712008f847a243fff88ec47823f1208910484245123892048c249126892849624c127894049c25212989444ac25412b89544b825912d89604c625a12f09744be1a31310997ffe26113209804d226613389a84d826b13409b44e027513709bc4ec27113a09c84e6278fff89dc4f427b13e89fc4f827913f0a005022821420a1450c2871448a0c51028a1458a3051a28e1478a4852629114a8a5c52829014c8a58345fff14d0a7453029b14f0a7c5402a11510a705462a41530a945502a91580aa856a2ab1538ab855ffff1560ac85622ad1598ad05702b615b8ae457e2ba15d8af057a2be1608b005842c31630b245882c81628b285982c71670b2c59a2d0167869fffe2d11690b505ac2d316a8b5c5b02d916d0b745b62df16e0b785c22e01710b8c5d62e41738b9bffe2e51750bb85d02f31748bb45d82ef1788bd85e02f217a8bd05ee2fc17c0be45f42fb17f0bfc6002fd1810c146023061820c2460e30b0d37ffc60630a1840c3461c3131878c406283121860c4462a31b18b8c5863031c18c8c6863a31efff8c7c6403211918c9c64c3241910c9465032a1948cac65a32e1960cbc6643301998cc466833519c0cd866e33919d0cf867e33b19e0d046841a4fff8d146863401a20cf468c3491a40d1c69834a1a68d2c69c3501a98d446ac3541a78d486b2358fff8d686ae35b1aa8d706be35d1b08d806bc3631b10d946c83661b38da06d236a1b60db46e436f1b58dc46e036e1b98dd06ec3771ba8de034a379fff8df06f437d1bf0dec7043801bf8e0c7023851c20e2071238b1c30e3870e38a1c80e3072a3921c88e6071a38ffff8e4c7383991cd0e807363971ce8e7873e3a31d08e9074a3a21d38e987563ad1d48ea07543af1d80ec47643b31cb0617ffe3b61dd0ed076a422212908c84e4261db90a084842921510ac85842e21690bc86043521910d3ffe43121990d887043721d90e487443c21e90fc87c440220910c884445223112488e44b222114489444e224114c89a44c228113c8a43b90d47ffc77045822a91508b245a22b115c8b845b22e917c8bc46023091908c446623191948ce4681dd91b08d5fff23491ac8da46f23711c08e247223a11cc8ee47523d11e08f247b23e11d890047e23e91fc902482241921090c485246922077a1a9fff921c916489245124091848f247124492449324c125492c49924a125c93649a24e128093a49ffff928c93c4a125392909444a925292989504aa25792ac95a4b425612b89624b225992c096c4b525c12e896e4bb25e92e49824be25f8ef0357fff26392f09844c026193189944c426293209924cf265933099a4d0267134c9a24d426a93489ac4d7fff93609b24db26f13809b44dc26e937c9c24e427293889cc4e327393a09d24ea27793b49d64f027713b09e24f327913d09ea4f71df06abffe4f627c13f09f24fa27e93ec9fc4ff2811400a085012819418a0e5052851420a1250d287942ca1c50c2887ffca2c5132889454a2451428b9464a3051d28d146ca3c51c28f9480a465252909498a4e5222941490a5252a29694aca623bf0d67ffca5c52c29814c8a5e53929a94dca6853629994e0a7853d29f94eca8253a29f1508a885452a19503ffe5462a5153ca9a5492a6151ca905502a9952caa254e2ab1548aa85572ad9564aaa55a2ae1560aba55e2af9588ac85602b315947801adfff9584ace5632b415a4ad456c2b595b8ada5722b795c0ae25742bc15ccaee5752bd95e8af25762bffffcafa57e2be1600b025822c2960cb0c5872c21620b1258a2c59630b1a5912c81650b1c58f2c99654b2e5922cb1668b365982cf0f0c35dfff2cc967cb3859d2d09680b445a42d4169cb465a92d61698b545ad2d596bcb5c5b12d816cbffe5b32da96d0b6c5ba2dc96dcb765bc2dc16f8b825c02e19708b885c92e3171cb8a5cc2e41738b9463331a18d4c7a63631b98f0c725cd1e306d4c71fff31d18fcc7663e3201914c846413219910c8c6483249928c9864b3239934c9e650328fffcca664e329195ccb465532b1950cb065932e196ccbc65d330197ccc26663319990cd0662332999ccd266b33619b8cd466d33899c0b963c40d999bfffe67533919d8ce867333b99e0cf267c33d99e8d0067d34099fccfc6823419a10d0a686343fffcd126883451a2cd1868e3469a4cd1e6943489a48d2069534b1a60d3269734d1a6cd3869d34f1a88d4269f3501a90d4c6a535197447901b7353fffcd546af3569ab8d506a93581aacd666ac3591ac4d686b635b9ad4d706bb35e1ae4d75fff35e9b0cd7c6c035f9b08d826c43639b18d8a6c93641b28d986cd3671b44d966d03679b4cda46d536a1b64dae6d636c1b70dbc6db2e78f0435e6dd36d1b8bffe6df3701ba0dc66e13729b98dc86ea3739bacdde6ec3749bb4de26f037a1bbbffe6f23799bd8dee6f837d1becdf86f937a9bf4dfc6ff3811c04e067003829c10e0e7063851c24e167083869c30e207123871c3ce225d01e506cbffffff3899c50e2a71738c1c64e3671a38e1c58e3a71f3929c78e4c7213901c88e467293927fffffe7273961ca0e5672d3951cb8e627323979cc0e6873839a9ccce7273639d1cdce7674039e1cf4e7e7413a21d08e8674839f1d18ba43c70d81d1ce8bfff3a61d38e9274b3a51d34ea074f3a91d44ea67543aa9d5ceb275b3ab1d60eb475e3ae7ffcebe75d3b11d80ec67643b29d84ed27663b41d9ced476b3b61db4ede7733b71dc0ee27723bb9dd8eea7743bc1df8ef277a3bd97507961b93c0fffcef877d3c11dfcf007873c19e14f1078b3c21e30f1278a3c69e3cf0c78e3c81e4cf25fff3c89e50f2a7963cd1e5cf307993cd9e70f4079f3ce9e78f487a33d29e9cf4c7a93d59ea0f547ac3d71eb4f5e7b03d89ec8f667b42eb8f243707b53dcfffc36c7ba3de1ee0f7a7be3e01eecf7e7c33e29f04f847c43e39f28f8c7c93e41f30f961ba3e6fffcfa27cf3e91f54fa67d63eb9f6cfa87d83ec9f68fbe7dd3f09f80fb87e5422212108a7e2423a11909284e425212cfc65d81e686f3ffe84d426213d0a2850429a1490ac85442aa1690b285e42c215d0b885b42ea17d0c4865430219d0c6861fffa1a10c886643521a50d886e435a1b50de87443821c50f287343921e10ea87743b22010fe87a43e21f510287b4419f78bb23cf0df220bffe885443a1f9108886444222911288d445a23112088e449223d12689144aa25913c894fffa26913089c44ca26d13a89745022911448a544fa28d1428a6453a2a11588ab45522b51528b045722d91628b2457a2cd1688b53f4177879c1bdfffa2e11748b945da2f117a8be45ba31117e8c246023051868c546423191968ca463a32519bfff467a3311a08ce46923451a88d346aa35d1ac8d846d236d1b28dc46f23751be8e2470238d1c88e6470a3a91ca8e7474a3a11d67ea2ed0f30377fff47723b11da8f4478a3bd1e68f047b23c91ea8f747d23e11f28ff47e23f51fc8fb480a403ffe903482240920a906483a42d210909485244121890d487244921e91348a244522e91548b246523091b48e24752349244902478fd85e21e88701243fff48fa489246926492a4a125292b493a4b125c92a49824b525e931499a4c926893649aa4e926e938fffa4e527693c49f250127e9424a1a50528a9444a3252527a9474a4252d29494e4a6253529e9514a825512a69574aa9fa4bb83d30e125492b3fff4afa5592b095a4ae25792b695d4b0258d2c29624b225952cc9684b5259d2d296ffffa5b12d696e4b6a5c52e09734ba25e52e49754bd25e12f897b4bb25f92fa97f4c025dd3049834c0a61130a9864c3a62531098a3f697807a01bf4c6263fffe98b4c6a64531c9904ca26553309924c9a65933499b4ce266532e9a34cfa67934299d4d326813489a5fffa68934e9a94d426b13549ad4d5a6bd35c9b14da26c136a9b24d9a6dd3729bb4db26e93709be4de26f537e7ce2de8eb03369c14e02715385fff4e2270d3909c94e5272d39c9cc4e6a7413a49c64eaa73d3a29d34eb27513ae9da4ec7ffd3be9d94eda7713ba9e64f1a7793c09e24f227953ce9e84f5a7a93d89ef4f6a7a53e49ee52aa7c13f2a564f8a7d0fde5df1ea070fffea574f99fad3eca5d52f29614b8a5952d296d4bea6153129814c6a6553229994d4a695339fc7ffea68535a9b14e2a6d53829d14dea6e53929cd4eaa7653da9e14f2a7753e29e94faa7f53f2a01504a85540aa0d50ea884fd1fb8bc63d20e0aa13ffea86544aa2951ca8c545aa35520a93547aa45528a955492a5d52ca9954c2a69538aa154f2a7d541fff54eaa6d544aa35522a9554eaa85532aa5554aab5562ab555caaf5582ac5566ab255a2ae156aab655caae956e9fc3fa17907aa1c4fffaaed578abe55eaafd580ac3560ab15588ac65612b2958eac8566ab25596ace567ab41599fff568ab4d5a4ad456b2b655b4ad556bab715b6ad856f2b815baae15712b7d5c8ae8572ab8d5ccae95752bbd5ceaec579abb93ee7f62ee8f5c38dfff575abc15e4af1576abd15eaaf757cabed5f4afc57b2be15fcafd5802c055feb035812c15608b095837ffd60eb0c5852c2d61cb0f586ac41622b085892c4d628b1758b2c61634b1558dac65638b1e58fac85640b235922800fe65e11eb0714fe4b1d5917ffd64eb295932c95654b2b5942cb565cb2c5982cbd662b3259aacd1666b3659c7ffd6767f559f2ce966eb3959e2cfd67ab445a0ad01686b425a2ad1d692b4b5a62d1969ab485a7ad2969cb515a82d496a6b544fd9fdcbb63dd0e67ffd6b0b555ab2d656aeb5e5aead696b8b5b5afad816c2b625b1ad916ceb655b52d996d2b6cfffadb56d0b6b5b82dbd6e2b755b72dc96e6b745bb2ddd6f6b795bd2df16f0b7e5beadfd700b815c12e0d712b8c5c2ae1170c9ff3fc17987bc1cdfffae2d710b8a5c3ae3571cb8f5c82e45724b955ccae59726b985cbae5173ab9a5cfae79737fff5ce2e89742ba35d02e9d748ba55d5aea174cba95d52eb975abaf5d9aec5760bb25d62ed576cbb75dc2ee9772bc05ddaed13fa7f02f38f7c39cbbc5deaef9783fff5dfaf0d784bc55e22f19790bc75e4af29798bce5e6af2d79ebd15eaaf517a0bd3fffaf497acbd95ebaf697b6bde5eeaf717c0bdf5f12f857c6be85f2af917cebe65f4afb97dabea5f5afbd7d8bf05f8a7f8ff25ee1f0073fffe5e85f9afd17eabf65fc2ff17f2bfb5fd30017eebfd5ff2ffd808c01602b029804c0860197c5817fff607b01d818c0d633b19981cc6b63431b58d2c6e63631bd8d4c70638b1c98e8c7663c31cd8eec7963ab1e98f6c105011ffcbde3e10e81f998fcc7dfffb1fd8f8c836403209902c84643321590ec89644322991ac8e645b23d924c8c401b241922c94fffb255926c9664cb26992ec9e64db261938c9d650b27d944ca0651b299948caa652b2a1956ca7654b2b580c9f53f2174c7841b16577ffd960cac658b2cd95ecb265b32f196ecb565a32e1974cbb65cb2f597ccc065fb305988ccafffb30998ccc5661b321996cc9666331d99cccd667b3419a6cd166ab3699a8cd666db3759becd866bb3819a4cde67130454108012fa0f8c3a5fff670b3719b2ce3674b3919cece667433c59d6ced672b3b19dccea677b3c19e4cf367ab3ed9f3fff67a33d99eecfc67eb3f99f0cfa680b401a04d0467fb419a0ed08682b40da12d0c686b429a1ed0b688b441a1cd1260928110045f01f2074fffed14689b455a34d1768cb459a3cd1c68db461a3ad1f691348da40d24692b499a42d2769534a1a52d2cfffb4b9a60d2d695b4bda62d3369934e5a68d3669c34dda74d3c69db4f9a80d356a1b4f5a7ed416a3b511a8ac155009fe8bca3d80e3fffda94d4b6a13521a98d466a4b535a9cd4f6a8b541aa4d546ac354daaad596ab3569aaed5c6af356dabad626b07ffdabed616b1b591acad676b335a1ad2d6b6b535b1adad6e6b7b5c1ae2d736ba35d5ae4d766bf35e17e49e13e816fc75c19d6bcb5efffed776bd35f5b02d7c6c035fdb04d866c3b60db0ad846c43631b16d8e6c4b629b21fff6c9363db1ad916cab651b26d966ccb65db30d9a6cdb671b3ad9f6d0369db3cda26d0b691b46da56d436a5b5adac6d3305d4068002f90f983abfff50336a9b56dae609b6c1b5edb26d9b6c5b68db86ddb6d5b6edb66de36e5b74dc06deb6fbffea056e0b059b88dc26e436fdb8adc96e5370db96dc66e3b735b98dce6eab751b9edd16e93759ba0dd96ec375dbb6dda60c281d0085f31f10745bbaddc6ef7ffdbbede06f0b791bc6de26f337a9bcede56f6b7a1be0df16f5b7b1bdedf56f77ffdbe4df36fb37ddbf6df46fc37e5bfadff6fe37f9c00e017013811c0ae077033829c18e08704b835c1ee1070e3839c16c1b505201cbec3e50ea3845c24e1bfffb855c28e1370eb885c3ee7770f39e9cf2e2073c39f1cf6e7d73f39fdd04e807137ffdd02e87741ba15d08e867443a25d14e8d747ba59d16e8c7483a4dd1ce9174a3a49d2ee9974aba7dd34ea374c3889832a0940297e07ce1d6fffba6dd38e9d74f3a81d44ea4750ba9dd4aea67543ac1d52eaa755bab9d58ead757bac5d67fff7593ad1d6aeb775b3ae9d70eb975dbaf1d80ebf75f3b0dd7aec17623b15d8cec7764bb09d94ecb7673b21d98ecf711b0514228062fb8fa43b1fff766bb45da4ed376a3b41db0ed66fd3b69daaed776cbb6ddb8ede770bb7ddbaee37703b8bffeee4772bb9ddcce03774bba9dd0eeb7763bb5ddceef778bbcdde0ef47793bd5df0ef777cbbe9decefc77dbbf5dfce24610a8410145f91f4075de01fff77fbc05e04f037823c15e10f077833c25e1af0b7853c39e22f0c787bc49e20f1378a3c6bffef1578b3c6de30f1c78f3c65e2ef1f78ebc81e46f217933c95e48f277913ca5e50f2c7953cbde56f3279a3cb9c4ac22509a03cbea3ed0ee7ffde66f2d7983cd5e62f3679bbce5e70f3a79dbcf1e7af3e79fbd01e82f427a2bd11e86f497a37ffde90f4a7a5bd41e8ef4e7a63d3dea8f4d7aabd4dea4f517ab3d61eaef5a7adbd65ebef5e7aebd81eb8f647b2b89d834a1440417ec7d41d9fffbd8dec2f627b3b8a1eccf6b7b63da1ed2f6a7b6bdb9ee0f717b93dd5ee6f6f7ba3dd9ef7fff71a3de1ef2f777bd3df5efcf807c0bdf1efef837c13e11f0af877c33e31f12f887c5be29f1af8f7c73e41f26f9171530914248092fd0fac3b5fff50b308df24f947cabe59f30f977cf3e65f36f9a7cebe81f3ef9c7d13e85f4afa37d23e9d42ac26fffbea1f4cfaa7d4beb5f58fab7d73ebdf66fb07d93ec5f68fb67dabeddf70fb97dd3eedf78fbf7e0bf09f80e2c612a86101c5fc1f6076df7afc5fffbef942efc67e3bf21f86fc97e53f11f9cfcd7e63f4df96fd17e83f49fa8fdc7e7fffd436fd57ebbf65facfd87ed3f6dfbefde7f0bf89fbafe07f1bf95fc8fe77f43fadfd2fea7f73fb1fdefed7f83fc9c52c2850d2058bfc3f40f1b0a7ffefe67f8bfd1fe6ff57fb3fe5feeff87ff3fedfff000802c00e003004803c00a011006fffb09e01300a806402e01b00e807c04202301280ac05202f01e809c05a03101f80cc22203508980dc22a11908b80e38d5854a1940618047e01dffffc23611f08e8484246125094849c08a12b09684bc26213309a84e426e13b09e850428613f023fffc2921470b185142a21530a6852c29e1570ad85742aa15f0ac85842ca1710b485bc2ce16d0ba85dc2d617302071930b54388173030fd43c9fff2fec08603b0bf85ec30617d0bc86143121810c6861c31618f0c886543261970ce8684333fff025867c344bab0d47fe435e19b0d886943561ad0d386d43721b30db872437e1bb0de87143821c30e7871c3a2048e38615a88501a5ff1f70777ffee36872c3ae1d30ea876c39a1d90ee87843be1ed0f187ac3ce1e50f987bc3ee1e90f887d7ffdc670fe87e43f62030ff880440e20b104883442a20f102884443221310b887c44221b111889446621d114889c0b1c56c2f50ea02cc063f20f0fffe22d026814445623711788c446a23911d890447a24711f890c49224512589344a224f12e817c4a625512dfffc4b1ffb132897c4ce25713189ac4da26913889844de27b13989f44f228913b89fc506275140813b8598129f83f3975878a1b4814c517fff02d8a3451e2851498a5452229714d8a1c5322a114e8a7c54a2ab1548abc55a2a3fff819c0d22a71588ad45662b715c8aec57a2bf1648b0c5822d51658b1c59a2c51678b445a62d716c8b745b62e103171cb0b143c8123058fe83d3fff8b8c5be2e51748bbc5ce2ed1758bc45e62f917a8bdc5f630317f8bf460230d1838c4c60bfff1848c2c62a30f18e8c4462e32118d8c6463e32d1918c9c6523251958cbc6663371988d0468a33519d8cf467205ce3b617287d0206051fb0795440e378cffffe3431a38d3c6963491a88d5469a3591a98d6c6ae3631af8d846ba3651b38da28a3fff1b58db38ea36f1b98dc46ee3751bc8dec6fe3851be8e047063891c38e2c72638d1c78e547223971cc8e740d5c78c31516206cc0e3f90f47ffd028a2381bc7360551d08e8c73e3a91d28e9c75e3ab1d88ecc76e3ad1df8ed47723bd1ddfffa06144b043822c7923cb1e18f147823cd1e38f3c7aa3d31e88f5c7b23e11ed8f8c7ba3df1f38f947d63ed1f881838f986ca2940c98207ee1e671ec7ea3f31fdfffc7ee3f91fe8ffc806401202902480e40d208902c82640f20c9074836420e40909fffe41f211909485242d21790cc87243121d90dc85643521e910c89e44d228914c8b645522b94d48b245f03271fb0c14448113000fbc3bce179177ffdc83230918c8f646523394dc8d253329c94fca7654929e9504a8a54b2a1953ca9a47ee42fffcaa1c31237951cab25572b09554ac65532b2956cad656d2b9959cae25692ba95f4ade57b2bb95e4906088e4361928910266021f88782587240fffcb0657f2c49604b0a5932ca963cb225972ce9664b3e59b2d2968cb4e5ab2d89687ffe46b2d496b4b665b72d796f4b6a5bf2e0974cb965c32e39724b9a5cf2eb9714baa5eb2ed9744bb25df2f0924c119c88c335152068c123f80f3b91ffff0478254bba5f12f19104bca5f32f697bcbee5f52fe97e4bf65ff3019804c0a609306fffb91a09703a981c90a60b308983cc3e61330c986cc4262531398a4c5662330e98bcc5a63131b98ccc6a6392448263925870a2740e98307f61ea61cc8fa48ffff98fcc7a63b3209924c8e64b326993cca265732a994ccb265b3309974cd2663243fffb0d266d236997ccca66b33399d4cde67733e99eccf268334399fcd026853449a2cd1e6913469a5cd3a49104972530d545a8203050ff83dbfff82441366953559a4cd3248b3519a94d366a93589ab4d5e6b335b9a9cd6a6b93609aecd7bfff04e827c91a6c535f9b1cd966d13619b4cd926d536f9b74dae6e136d9b8cdca6eb3769b9cdde6d93749bfc95e0a4e4c61da8fd03861d20607efffe7a16e9c7de6f337a9bc4dee6f93829c0ce027073849c34e2e70f3889c4ce1671538d9c67ffdc8b25c9c74e3e7213913d14e5a7273929cbce6273339a9cf4e6e74739f9cece827393a59d0ce9a7493a292a4175c9ec405172078c1a3fc0f5fffe4ad259925c96a7513a79d4cebe75b3aa9d74ec67693b09d9ceca76b3b79db4ee27733bbfffc9564c324d9dec87e7753bc9e3cefe77d3c69e44f127933ca9e2cf327973cd9e7cf3a7a53d49e9cf427a325b828392d89ea3141698708161fa81e7ffe7ab3d79eb4f627b73dc9ef4f7e7c13dd9f0cf8a7c73e49f34fa27d33e59f5cfb27cffff9f6cfba0773ef9f94faa7e93f09eccf027573949becd9a69f338990cc2a5e72dc962caba7e73f79fb4fd64d7060730b0f547c82e30f10343f9fff92c4fe27f32389fdd0027fb3fa82d500a7fd3ffa054ff2803406a01d016817409a06d0320abfffa07503e47525da08504e823412a0ad05e829416a10506695b4aba5650869554aea59d2be9654c2a11c97a0a8e4d61e28c103e60e1fe87b1839fff815c0da4734b1a5a52c296f4b5a5b52e29794c4a60d2e69874baa62d31e98d4c8a67c1c98754c9fffc16e9954ce91dd3329974cda6c534e9a34d0a6e53669bb4daa6dd37a9cf6bba6fd3829c342292940e1c5ac1f5071ff4bd23db0e57ffe445428a71c15a8494e5a12d3929c54e6a7453be9e14eaa7953c69e74f4a7ad3dad796d6fffc17284d42ea7dc88e9f142ba7bd3e69f94faa7f53fea0f4fda84d406a0d701b74db4ad7d508b5fd43e87b26382f394d8a4a41418187c81c1fdfffc97e87143fa34542aa1750ca86d43aa23512a88544ea2d514a8ed482a2b51ea8c548ea3f437fffc996873524a90d062a4b526a91549ea53528a9554bea5752ca96d4e2a6d534b69d4d6a6f6d4a9dd0f24db05f72730f94568213078ffc3dd24aa9ec933fff24ea9cd4eaa7d53fa9e550aa8754bb6d5b5edab540b755bb2ddd6ebb795c5e4c1264aa8fffea8954caa0c7d2a9b54fb76d542aa954eaaadc12db76f0b805c0ade36d9b605c0ee8b553a1d493e072e2e60ea830ff65ea1ec8723fff3c1a0d3142aa543baab555eab3558aaed56aab7563ab65592acf566ab155a2ad3565ad3fffd87f440ab555b6ad743eab755beae13c2ad45646af5573aae5516a5d517a8053a69a54bbb83dc62b7f44193641c5cc0c5152120bcc4040f0ff7ffe4cd270a0dd51aae957bab8d5f2af357eabed5feb03582ac0560eb09586ac2d62ab17590fffc9ba4cf587ac4564a885594ac9d656b2d599acc5626aef560aa4d4caa37504a76d35a97f6dcba3566a88726f839b98d8aaa404189888822200acbd117ffe8339425672b3b59eacfd66eb555abad6d6c6b595a9ad75b0eb876c2b5edb12d8dfff93955ca88f5afad81edeb415b8ad95702bad5c1ad9dc6ede7748aec5b06e0b6efb6c56fb199706af7d11a505076732315148683231090403ff03f820fffe80ea0bada512ab1d5c2a24d712b8d5c8ae2dc26e35708b8e572ee3d8e5b8ce38e0e8a2f8317ffe8cd5caa15513eb935dbae3d732d8b5d0ba4dbd31f56ddb7bdc3b1f970bc676392e415eda27494207ae2f60f2834ff85eb1ed0727ffe61072a49d2b6b6c9ae756dab6f444aecd6e6e3f71dade575ee4b72fc7f5b831a18cdc7db99bfff4522f6576a5075cfaeed772bab5deb63d782dbd6f5b91655ae5d730b8563f71cd8cfc94dd2abbf46993bc185ca0c43519a088c224000f7c14e0c9fffa0ed68ab43427ad2d7b28595f1b90dc8ee69732b98dcdae6792ac95e5632af92883afffe0af451a285b868535e1af7580ebe16cab7c5c9ae6b747ba65ce725b70fc7fe39f1a395bba5d7ca8ab271832b955884a3241198488021f0fffd0c14695f5a025cf2d91262af9d736e9b5d3bb05d76eb9737ba76513259942ca0e50327ea44fffca168a9606a365876c6975fafc5d92f77776be96612f1b959c0064bef49901c75634f2877e9b25d14e4ed063728b11146a82430990083e3465a37d1aabe95e2ba857e6bf75f7fffdd3ebed73dbaf5d86ee9773caee61f33d95acc3666ffff456b025162c1542db0e586adbf6f6b9c5c92ea573acc2dd8f2bf948c98dc332078ecc6ae672eeb5fca36ca1a0f4e6562c291d06c62520a080ffff224943d832c0b754bbd58ceea361fbbdde2af1d976bc5e51af198e8cb8e5c32df96ecb6fffec0f621928d82244b762b04dd96eef78fbbcdf5733b988bd3e57328b92ebc864031d38d2cb9defac3746b94541e5cc4c5352320d4c4841310139a7fff631bbc5836f257a2b195e96c6d7a3bd0dea33137a9cba66872e59b6ccfe6833679b2fffd84ec98e30b0f58d6e7777ebde5e46fd57d3bd5668f315975caf651f261846c8163af1a99b7c00d98e90128983bb99d8aca4541a188c824201afd507ac47fff905583ec49622b86dd9aef977dbc0e62f3199a2cda669339b9cccdc672b3935e493ad8468f960ebdd7ffec4b637be8deb2fd19b9cd366372f1961ca564cf089905c77635f39d7ffb135072416ffa6f4af6138e7b62d28e50307fff622c1468915fdb1c515eed3767bbfde032397a6c8d6467231917c8b6457229913c896447ffec4182c51668dd782b05d882f737d0bf3e72f36b9a5cc765df2c1949c99610f2098edc6b646effd648a3fca220f0e6b62ba92507062720b08164f145bbcadeaffff753bb4519eed75febf666f339f9d4ce8e79f3cd9e5cf2678f3c59e1cf04a2ffff7b8a39d97e85f7aebca5f3efcd7fdce866ef34f98fcbce58b297934c8ee41b1df8d8cf4610ac9347d939c199cb2c4651ba098c2a4040f9fffec2503e72b58f2c4f62abccddaaf2f796bed5f66f277d7beb606afa9818c0be05b02b8147347ffec53040af2e122c95660c025fb6fb17bfbd6de62f0976dbab5cfee51711b7d5b8ed999d5c0dd8ea90527c833b949890a38413985880a1f4fffd799caf471af3d8e6c21614af1d8fac7b641b1dd90ec9b64fb275992cf5679b30d9decedfff72d51cacc5657b2058aec33601af5d752b7b5a6ac7d5e2ac354aa99d472a0b4eea6bd30337b7eeb3c51fa51907b73531654908373131054409fffa385fbefd7642beddfc64f37f2bf866434339d3ce9685b3d9a14d09e84b423a10d07e83bfff27bbded206ccb7b0bf9e00afb9819cf5675b37f9a8cc8e5eb2c794cc9ae47b20f8f0c6ce86b08f67ba3a4a360fae6c62d292907262820b881a867fffa25d216c5179bb185ecaf81803c02e01b06b834c19e0cb063830c17e0bb05b82cc15d0c7fff476b235133093653c0ee01efeb7debe0decef39785bb75d5ee81729b895beedc96cdd0ae0e2cf948493d41a5cb0c4751b2094c284030f941f2ca9647fffdf0af93650be3df1af8b7c4be1df770977e1c3be1db0eb874c39e1cb0e3870fffc1a2cd167db1fe11706f81ec045fdefc17cbbda5e76f0d76fbac5d06e55713b7e5b96d9da17c3cd9468b928f83f39b58b8a4b41d18a483020762dfffe8f345daf558b2ff37afbe567a74379ebd17e8bb375a2cd15e8ab453a28d13e89b44bfff624d0d6907655c11e146ccda1dc1d67bf3b19c1cd5664f2f9965ca764df241909c79636f46387fb3fd1e2523080737b17949a83c3159068413fffb33e07f04166bc12e07340d809cf6e80f405a01d0067ff3fd9fdcfe67ef3f59f9cfc67decfd7f8c057ffeca5821c1ee8b743984acf7675f3819a9cc965ef2c994dc9b647f2118f1c6d68130f1669a2f494e084e31610283cffc5ed1ee072ec05618a437ffec2b65db2c5a16d09683b415a06d01696b4ada52d27692b48da42d1f68eb46d187fff687b37596ec8962db0b57febd15d1add568eb19575aaf551ea61519a8153ae9a94bdd1a6032d3948b93f41a9cb8c4b51d20a4c304070fb7ffe0db432b17d9b3045827d25e8cf465a48d18691b48ba44d21e90b483a40d1fe8fb47ba3cfffc1ae911659b4be1eb09da35d0c681f3e19d9cdf66af32997dcb3653f271921c8563cf1b9a4ac1359b686928e841b9c98c2a5041f98b883a20cfffd17f06d84cc0760f343da62d23e9834bfa5ed2ee9734b7a5ad2ce9634afa56d2ae9534a7fffbf160428b583ec3e692746da1fd0467c73b59c2cd666572fd967ca864e724590bc7a63774c984fb4cd22652b084739b1894a2840317907841bfff70cc8f30ab854c29d95b0d17f4c3361970c9863c3161870c185fc2f61770b985bc2d6167fff66a93461f5c35850c1ce0930177f6befdf22f6379abc1ddb2eab73eb93dc42df36e2b65e8170cf69aa43ca420fee6e62ea93107662a20c8823fff47aa31529a8eb48aa46528a9434a0a4fd27a93b49ca4dd26a933498a4bd25a92b494a49fffe91b477a32513686d41fa044fc67b53c39d64e566fd3679a84ce664530b97a4b7658d2afce1e1aacdf4a39494205ce0c5f52720f4c5841b1057ffe4d3686c4d603f13180dc4b6257129893c49624712188fc47623711988bc45622711188794a5a63fff87bc36613707f828c08dfeafc77ccbdade7af0f770bacdd0ae57714b7edb9ad9fa4cc4cda328f726a82cb92186ea2640a98107e61e2b38d9c3fff689b445a2ed3b6b3b595ac6d616afb575ab6d596abb555aa6d516a7b535a96d49fffb4dda2ace765cb22d8bac2f600af4d74ab775a4ac6d5daabf548a98d46aa074eca6ad2fb4c387eb5ad292527082738b18149e83e3169070417fffc36e207107882d26eaa354faa6d52ea93547aa2d50ea8353fa9ed4eea73537a9ad4cea63fff852c4be0ef0d3a63d2868e7445a0bcfa677738d9afccc66072d5953c9e649721d8f7c706ab31016b4a53ca5a10ae74631a94908263020f883acebfffd4ad9ca8c1a92d48ea4351fa8ed46ea33517a8ad44ea2350fa86d42ea13507a82d40dadffffaaba31d9d34cda4fd1c68874159f3cee671735d997cc065a72a593bc9264371ed8dfd4a6212d4148f94041bdcbcc4d51e20acc344090fc5297fffadad6cdadb553ad6d6aeb535a7ad2d68eb4359faced66eb33597acad64eb2358fac6fffd24755ba96b4f69a34a3a3ad11e8333eb9dece3e6c3333982cb5e55327b926c87e3e31c3ad7c4ddae295129784339d58c8a5342118c484020ffffda8b0ad8b1c35e2bf15d8adc5662af1558a9c54629f14d8a5c52628f1458a1c50627f13d6b9fffe27310b86ec2be103053812bfddf92f9b7b6bcfde22ee375aba1dcb2e2b6feb73db434cf8b2b50d2424ff06e72eb13147682a30c90203effffc6563271918c7c6363171898c3c6163071818bfc5f62f71798bbc5d62e71718b7c5b62d7fff8b3c4ee21b0df858c20e0ab0277fcbf2df3af6f7a0bc4ddcaeb7744b96dc5adff6e8b68eb6f1976baa54ca6210ee76632a9510866322108842cbda7fd3f69f7fffa7bd3d69e74f1a77d3b69d74e9a73d3969c74e1a6fd3769b74d9a6bd356b63fffaaad49d96b4cba4ed1be8834139f2cede71335b996cbfe5a32a393ac91e4331eb8ded3e62c2d3f48e93ec1b1cb6c4a51ca0a0c2e4060faffff589ac3d616b07581abfd5f6af7579abbd5d6ae7571ab7d5b6ad7569ab3d596ac7561aafd6e7fff55da97d4069a74a5a3bd1268373ed9dfce466c7335983cb6655727d927c8863e71c5ac5c5a5a8e925281838397d89ca3d416186c8141f9
open Friedland.Binary.PivotSteps
def mask := geometric 6877 7139
def z0 : State := (groupRows 6877 59 (row 13 23 23 P) 121 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 6877 mask 15 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 6877 mask 15 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 6877 mask 15 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 6877 mask 15 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 6877 mask 15 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 6877 mask 15 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 6877 mask 15 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 6877 mask 15 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 6877 mask 15 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 6877 mask 15 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 6877 mask 15 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 6877 mask 15 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 6877 mask 15 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 6877 mask 15 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 6877 mask 15 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 6877 mask 15 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 6877 mask 15 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 6877 mask 15 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 6877 mask 15 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 6877 mask 15 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 6877 mask 15 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 6877 mask 15 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 6877 mask 15 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 6877 mask 15 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 6877 mask 15 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 6877 mask 15 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 6877 mask 15 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 6877 mask 15 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 6877 mask 15 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 6877 mask 15 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 6877 mask 15 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 6877 mask 15 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 6877 mask 15 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 6877 mask 15 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 6877 mask 16 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 6877 mask 16 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 6877 mask 16 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 6877 mask 16 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 6877 mask 16 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 6877 mask 16 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 6877 mask 16 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 6877 mask 16 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 6877 mask 16 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 6877 mask 16 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 6877 mask 16 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 6877 mask 16 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 6877 mask 16 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 6877 mask 16 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 6877 mask 16 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 6877 mask 16 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 6877 mask 16 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 6877 mask 16 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 6877 mask 16 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 6877 mask 16 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 6877 mask 16 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 6877 mask 16 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 6877 mask 16 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 6877 mask 16 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 6877 mask 16 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 6877 mask 16 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 6877 mask 16 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 6877 mask 16 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 6877 mask 16 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 6877 mask 16 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 6877 mask 16 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 6877 mask 16 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 6877 mask 16 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 6877 mask 16 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 6877 mask 16 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 6877 mask 16 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 6877 mask 16 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 6877 mask 16 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 6877 mask 16 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 6877 mask 16 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 6877 mask 16 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 6877 mask 16 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 6877 mask 16 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 6877 mask 16 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 6877 mask 16 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 6877 mask 16 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 6877 mask 16 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 6877 mask 16 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 6877 mask 16 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 6877 mask 16 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 6877 mask 17 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 6877 mask 17 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 6877 mask 17 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 6877 mask 17 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 6877 mask 17 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 6877 mask 17 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 6877 mask 17 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 6877 mask 17 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 6877 mask 17 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 6877 mask 17 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 6877 mask 17 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 6877 mask 17 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 6877 mask 17 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 6877 mask 17 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 6877 mask 17 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 6877 mask 17 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 6877 mask 17 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 6877 mask 17 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 6877 mask 17 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 6877 mask 17 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 6877 mask 17 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 6877 mask 17 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 6877 mask 17 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 6877 mask 17 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 6877 mask 17 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 6877 mask 17 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 6877 mask 17 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 6877 mask 17 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 6877 mask 17 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 6877 mask 17 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 6877 mask 17 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 6877 mask 17 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 6877 mask 17 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 6877 mask 17 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 6877 mask 17 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 6877 mask 17 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 6877 mask 17 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 6877 mask 17 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 6877 mask 17 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 6877 mask 17 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 6877 mask 17 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 6877 mask 17 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 6877 mask 18 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 6877 mask 18 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 6877 mask 18 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 6877 mask 18 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 6877 mask 18 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 6877 mask 18 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 6877 mask 18 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 6877 mask 18 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 6877 mask 18 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 6877 mask 18 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 6877 mask 18 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 6877 mask 18 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 6877 mask 18 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 6877 mask 18 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 6877 mask 18 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 6877 mask 18 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 6877 mask 18 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 6877 mask 18 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 6877 mask 18 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 6877 mask 18 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 6877 mask 18 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 6877 mask 18 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 6877 mask 18 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 6877 mask 18 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 6877 mask 18 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 6877 mask 18 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 6877 mask 18 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 6877 mask 18 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 6877 mask 18 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 6877 mask 18 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 6877 mask 18 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 6877 mask 18 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 6877 mask 18 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 6877 mask 18 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 6877 mask 18 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 6877 mask 18 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 6877 mask 19 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 6877 mask 19 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 6877 mask 19 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 6877 mask 19 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 6877 mask 19 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 6877 mask 19 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 6877 mask 19 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 6877 mask 19 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 6877 mask 19 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 6877 mask 19 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 6877 mask 19 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 6877 mask 19 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 6877 mask 19 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 6877 mask 19 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 6877 mask 19 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 6877 mask 19 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 6877 mask 19 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 6877 mask 19 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 6877 mask 19 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 6877 mask 19 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 6877 mask 19 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 6877 mask 19 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 6877 mask 19 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 6877 mask 19 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 6877 mask 19 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 6877 mask 19 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 6877 mask 19 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 6877 mask 19 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 6877 mask 19 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 6877 mask 19 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 6877 mask 20 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 6877 mask 20 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 6877 mask 20 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 6877 mask 20 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 6877 mask 20 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 6877 mask 20 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 6877 mask 20 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 6877 mask 20 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 6877 mask 20 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 6877 mask 20 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 6877 mask 20 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 6877 mask 20 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 6877 mask 20 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 6877 mask 20 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 6877 mask 20 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 6877 mask 20 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 6877 mask 20 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 6877 mask 20 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 6877 mask 20 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 6877 mask 20 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 6877 mask 20 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 6877 mask 20 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 6877 mask 20 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 6877 mask 20 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 6877 mask 20 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 6877 mask 20 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 6877 mask 20 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 6877 mask 20 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 6877 mask 21 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 6877 mask 21 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 6877 mask 21 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 6877 mask 21 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 6877 mask 21 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 6877 mask 21 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 6877 mask 21 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 6877 mask 21 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 6877 mask 21 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 6877 mask 21 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 6877 mask 21 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 6877 mask 21 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 6877 mask 21 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 6877 mask 21 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 6877 mask 21 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 6877 mask 21 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 6877 mask 21 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 6877 mask 21 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 6877 mask 21 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 6877 mask 21 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 6877 mask 21 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 6877 mask 21 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 6877 mask 22 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 6877 mask 22 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 6877 mask 22 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 6877 mask 22 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 6877 mask 22 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 6877 mask 22 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 6877 mask 22 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 6877 mask 22 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 6877 mask 22 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 6877 mask 22 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 6877 mask 22 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 6877 mask 22 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 6877 mask 22 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 6877 mask 22 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 6877 mask 22 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 6877 mask 22 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 6877 mask 22 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 6877 mask 22 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 6877 mask 22 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 6877 mask 22 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 6877 mask 23 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 6877 mask 23 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 6877 mask 23 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 6877 mask 23 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 6877 mask 23 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 6877 mask 23 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 6877 mask 23 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 6877 mask 23 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 6877 mask 23 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 6877 mask 23 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 6877 mask 23 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 6877 mask 23 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 6877 mask 23 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 6877 mask 23 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 6877 mask 23 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 6877 mask 23 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 6877 mask 23 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 6877 mask 23 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 6877 mask 24 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 6877 mask 24 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 6877 mask 24 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 6877 mask 24 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 6877 mask 24 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 6877 mask 24 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 6877 mask 24 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 6877 mask 24 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 6877 mask 24 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 6877 mask 24 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 6877 mask 24 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 6877 mask 24 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 6877 mask 24 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 6877 mask 24 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 6877 mask 25 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 6877 mask 25 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 6877 mask 25 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 6877 mask 25 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 6877 mask 25 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 6877 mask 25 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 6877 mask 25 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 6877 mask 25 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 6877 mask 25 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 6877 mask 25 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 6877 mask 25 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 6877 mask 25 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 6877 mask 25 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 6877 mask 25 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 6877 mask 26 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 6877 mask 26 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 6877 mask 26 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 6877 mask 26 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 6877 mask 26 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 6877 mask 26 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 6877 mask 26 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 6877 mask 26 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 6877 mask 26 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 6877 mask 26 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 6877 mask 26 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 6877 mask 26 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 6877 mask 27 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 6877 mask 27 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 6877 mask 27 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 6877 mask 27 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 6877 mask 27 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 6877 mask 27 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 6877 mask 27 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 6877 mask 27 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 6877 mask 27 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 6877 mask 27 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 6877 mask 28 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 6877 mask 28 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 6877 mask 28 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 6877 mask 28 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 6877 mask 28 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 6877 mask 28 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 6877 mask 28 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 6877 mask 28 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 6877 mask 28 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 6877 mask 28 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 6877 mask 29 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 6877 mask 29 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 6877 mask 29 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 6877 mask 29 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 6877 mask 29 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 6877 mask 29 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 6877 mask 29 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 6877 mask 29 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 6877 mask 29 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 6877 mask 29 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 6877 mask 30 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 6877 mask 30 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 6877 mask 30 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 6877 mask 30 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 6877 mask 30 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 6877 mask 30 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 6877 mask 30 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 6877 mask 30 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 6877 mask 31 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 6877 mask 31 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 6877 mask 31 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 6877 mask 31 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 6877 mask 31 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 6877 mask 31 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 6877 mask 32 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 6877 mask 32 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 6877 mask 32 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 6877 mask 32 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 6877 mask 32 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 6877 mask 32 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 6877 mask 33 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 6877 mask 33 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 6877 mask 33 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 6877 mask 33 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 6877 mask 33 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 6877 mask 33 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 6877 mask 34 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 6877 mask 34 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 6877 mask 34 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 6877 mask 34 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 6877 mask 34 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 6877 mask 34 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 6877 mask 35 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 6877 mask 35 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 6877 mask 35 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 6877 mask 35 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 6877 mask 35 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 6877 mask 35 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 6877 mask 36 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 6877 mask 36 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 6877 mask 36 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 6877 mask 36 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 6877 mask 37 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 6877 mask 37 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 6877 mask 37 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 6877 mask 37 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 6877 mask 38 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 6877 mask 38 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 6877 mask 38 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 6877 mask 38 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 6877 mask 39 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 6877 mask 39 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 6877 mask 39 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 6877 mask 39 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 6877 mask 40 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 6877 mask 40 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 6877 mask 40 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 6877 mask 40 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 6877 mask 41 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 6877 mask 41 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 6877 mask 42 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 6877 mask 42 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 6877 mask 42 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 6877 mask 42 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 6877 mask 43 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 6877 mask 43 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 6877 mask 44 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 6877 mask 44 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 6877 mask 45 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 6877 mask 45 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 6877 mask 46 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 6877 mask 46 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 6877 mask 46 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 6877 mask 46 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 6877 mask 47 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 6877 mask 47 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 6877 mask 48 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 6877 mask 48 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 6877 mask 49 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 6877 mask 49 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 6877 mask 51 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 6877 mask 51 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 6877 mask 52 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 6877 mask 52 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 6877 mask 53 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 6877 mask 53 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 6877 mask 55 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 6877 mask 55 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 6877 mask 56 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 6877 mask 56 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 6877 mask 58 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 6877 mask 58 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 6877 mask 60 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 6877 mask 60 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 6877 mask 62 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 6877 mask 62 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 6877 mask 64 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 6877 mask 64 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 6877 mask 66 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 6877 mask 66 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 6877 mask 69 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 6877 mask 69 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 6877 mask 72 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 6877 mask 72 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 6877 mask 76 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 6877 mask 76 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 6877 mask 80 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 6877 mask 80 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 6877 mask 85 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 6877 mask 85 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 6877 mask 92 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 6877 mask 92 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 6877 mask 99 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 6877 mask 99 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 6877 mask 109 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 6877 mask 109 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 6877 mask 122 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 6877 mask 122 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 6877 mask 142 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 6877 mask 142 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 6877 mask 174 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 6877 mask 174 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 6877 mask 240 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 6877 mask 240 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 6877 mask 217 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 6877 mask 217 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 6877 mask 1 z238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 23 23 121 P 7121 ops=true :=
  PivotSteps.verify_of_pass 13 23 23 121 P 7121 ops (by decide) (by decide)
    (PivotSteps.append 6877 mask 15 7106 z0 z1 step0 (PivotSteps.append 6877 mask 15 7091 z1 z2 step1 (PivotSteps.append 6877 mask 15 7076 z2 z3 step2 (PivotSteps.append 6877 mask 15 7061 z3 z4 step3 (PivotSteps.append 6877 mask 15 7046 z4 z5 step4 (PivotSteps.append 6877 mask 15 7031 z5 z6 step5 (PivotSteps.append 6877 mask 15 7016 z6 z7 step6 (PivotSteps.append 6877 mask 15 7001 z7 z8 step7 (PivotSteps.append 6877 mask 15 6986 z8 z9 step8 (PivotSteps.append 6877 mask 15 6971 z9 z10 step9 (PivotSteps.append 6877 mask 15 6956 z10 z11 step10 (PivotSteps.append 6877 mask 15 6941 z11 z12 step11 (PivotSteps.append 6877 mask 15 6926 z12 z13 step12 (PivotSteps.append 6877 mask 15 6911 z13 z14 step13 (PivotSteps.append 6877 mask 15 6896 z14 z15 step14 (PivotSteps.append 6877 mask 15 6881 z15 z16 step15 (PivotSteps.append 6877 mask 15 6866 z16 z17 step16 (PivotSteps.append 6877 mask 16 6850 z17 z18 step17 (PivotSteps.append 6877 mask 16 6834 z18 z19 step18 (PivotSteps.append 6877 mask 16 6818 z19 z20 step19 (PivotSteps.append 6877 mask 16 6802 z20 z21 step20 (PivotSteps.append 6877 mask 16 6786 z21 z22 step21 (PivotSteps.append 6877 mask 16 6770 z22 z23 step22 (PivotSteps.append 6877 mask 16 6754 z23 z24 step23 (PivotSteps.append 6877 mask 16 6738 z24 z25 step24 (PivotSteps.append 6877 mask 16 6722 z25 z26 step25 (PivotSteps.append 6877 mask 16 6706 z26 z27 step26 (PivotSteps.append 6877 mask 16 6690 z27 z28 step27 (PivotSteps.append 6877 mask 16 6674 z28 z29 step28 (PivotSteps.append 6877 mask 16 6658 z29 z30 step29 (PivotSteps.append 6877 mask 16 6642 z30 z31 step30 (PivotSteps.append 6877 mask 16 6626 z31 z32 step31 (PivotSteps.append 6877 mask 16 6610 z32 z33 step32 (PivotSteps.append 6877 mask 16 6594 z33 z34 step33 (PivotSteps.append 6877 mask 16 6578 z34 z35 step34 (PivotSteps.append 6877 mask 16 6562 z35 z36 step35 (PivotSteps.append 6877 mask 16 6546 z36 z37 step36 (PivotSteps.append 6877 mask 16 6530 z37 z38 step37 (PivotSteps.append 6877 mask 16 6514 z38 z39 step38 (PivotSteps.append 6877 mask 16 6498 z39 z40 step39 (PivotSteps.append 6877 mask 16 6482 z40 z41 step40 (PivotSteps.append 6877 mask 16 6466 z41 z42 step41 (PivotSteps.append 6877 mask 17 6449 z42 z43 step42 (PivotSteps.append 6877 mask 17 6432 z43 z44 step43 (PivotSteps.append 6877 mask 17 6415 z44 z45 step44 (PivotSteps.append 6877 mask 17 6398 z45 z46 step45 (PivotSteps.append 6877 mask 17 6381 z46 z47 step46 (PivotSteps.append 6877 mask 17 6364 z47 z48 step47 (PivotSteps.append 6877 mask 17 6347 z48 z49 step48 (PivotSteps.append 6877 mask 17 6330 z49 z50 step49 (PivotSteps.append 6877 mask 17 6313 z50 z51 step50 (PivotSteps.append 6877 mask 17 6296 z51 z52 step51 (PivotSteps.append 6877 mask 17 6279 z52 z53 step52 (PivotSteps.append 6877 mask 17 6262 z53 z54 step53 (PivotSteps.append 6877 mask 17 6245 z54 z55 step54 (PivotSteps.append 6877 mask 17 6228 z55 z56 step55 (PivotSteps.append 6877 mask 17 6211 z56 z57 step56 (PivotSteps.append 6877 mask 17 6194 z57 z58 step57 (PivotSteps.append 6877 mask 17 6177 z58 z59 step58 (PivotSteps.append 6877 mask 17 6160 z59 z60 step59 (PivotSteps.append 6877 mask 17 6143 z60 z61 step60 (PivotSteps.append 6877 mask 17 6126 z61 z62 step61 (PivotSteps.append 6877 mask 17 6109 z62 z63 step62 (PivotSteps.append 6877 mask 18 6091 z63 z64 step63 (PivotSteps.append 6877 mask 18 6073 z64 z65 step64 (PivotSteps.append 6877 mask 18 6055 z65 z66 step65 (PivotSteps.append 6877 mask 18 6037 z66 z67 step66 (PivotSteps.append 6877 mask 18 6019 z67 z68 step67 (PivotSteps.append 6877 mask 18 6001 z68 z69 step68 (PivotSteps.append 6877 mask 18 5983 z69 z70 step69 (PivotSteps.append 6877 mask 18 5965 z70 z71 step70 (PivotSteps.append 6877 mask 18 5947 z71 z72 step71 (PivotSteps.append 6877 mask 18 5929 z72 z73 step72 (PivotSteps.append 6877 mask 18 5911 z73 z74 step73 (PivotSteps.append 6877 mask 18 5893 z74 z75 step74 (PivotSteps.append 6877 mask 18 5875 z75 z76 step75 (PivotSteps.append 6877 mask 18 5857 z76 z77 step76 (PivotSteps.append 6877 mask 18 5839 z77 z78 step77 (PivotSteps.append 6877 mask 18 5821 z78 z79 step78 (PivotSteps.append 6877 mask 18 5803 z79 z80 step79 (PivotSteps.append 6877 mask 18 5785 z80 z81 step80 (PivotSteps.append 6877 mask 19 5766 z81 z82 step81 (PivotSteps.append 6877 mask 19 5747 z82 z83 step82 (PivotSteps.append 6877 mask 19 5728 z83 z84 step83 (PivotSteps.append 6877 mask 19 5709 z84 z85 step84 (PivotSteps.append 6877 mask 19 5690 z85 z86 step85 (PivotSteps.append 6877 mask 19 5671 z86 z87 step86 (PivotSteps.append 6877 mask 19 5652 z87 z88 step87 (PivotSteps.append 6877 mask 19 5633 z88 z89 step88 (PivotSteps.append 6877 mask 19 5614 z89 z90 step89 (PivotSteps.append 6877 mask 19 5595 z90 z91 step90 (PivotSteps.append 6877 mask 19 5576 z91 z92 step91 (PivotSteps.append 6877 mask 19 5557 z92 z93 step92 (PivotSteps.append 6877 mask 19 5538 z93 z94 step93 (PivotSteps.append 6877 mask 19 5519 z94 z95 step94 (PivotSteps.append 6877 mask 19 5500 z95 z96 step95 (PivotSteps.append 6877 mask 20 5480 z96 z97 step96 (PivotSteps.append 6877 mask 20 5460 z97 z98 step97 (PivotSteps.append 6877 mask 20 5440 z98 z99 step98 (PivotSteps.append 6877 mask 20 5420 z99 z100 step99 (PivotSteps.append 6877 mask 20 5400 z100 z101 step100 (PivotSteps.append 6877 mask 20 5380 z101 z102 step101 (PivotSteps.append 6877 mask 20 5360 z102 z103 step102 (PivotSteps.append 6877 mask 20 5340 z103 z104 step103 (PivotSteps.append 6877 mask 20 5320 z104 z105 step104 (PivotSteps.append 6877 mask 20 5300 z105 z106 step105 (PivotSteps.append 6877 mask 20 5280 z106 z107 step106 (PivotSteps.append 6877 mask 20 5260 z107 z108 step107 (PivotSteps.append 6877 mask 20 5240 z108 z109 step108 (PivotSteps.append 6877 mask 20 5220 z109 z110 step109 (PivotSteps.append 6877 mask 21 5199 z110 z111 step110 (PivotSteps.append 6877 mask 21 5178 z111 z112 step111 (PivotSteps.append 6877 mask 21 5157 z112 z113 step112 (PivotSteps.append 6877 mask 21 5136 z113 z114 step113 (PivotSteps.append 6877 mask 21 5115 z114 z115 step114 (PivotSteps.append 6877 mask 21 5094 z115 z116 step115 (PivotSteps.append 6877 mask 21 5073 z116 z117 step116 (PivotSteps.append 6877 mask 21 5052 z117 z118 step117 (PivotSteps.append 6877 mask 21 5031 z118 z119 step118 (PivotSteps.append 6877 mask 21 5010 z119 z120 step119 (PivotSteps.append 6877 mask 21 4989 z120 z121 step120 (PivotSteps.append 6877 mask 22 4967 z121 z122 step121 (PivotSteps.append 6877 mask 22 4945 z122 z123 step122 (PivotSteps.append 6877 mask 22 4923 z123 z124 step123 (PivotSteps.append 6877 mask 22 4901 z124 z125 step124 (PivotSteps.append 6877 mask 22 4879 z125 z126 step125 (PivotSteps.append 6877 mask 22 4857 z126 z127 step126 (PivotSteps.append 6877 mask 22 4835 z127 z128 step127 (PivotSteps.append 6877 mask 22 4813 z128 z129 step128 (PivotSteps.append 6877 mask 22 4791 z129 z130 step129 (PivotSteps.append 6877 mask 22 4769 z130 z131 step130 (PivotSteps.append 6877 mask 23 4746 z131 z132 step131 (PivotSteps.append 6877 mask 23 4723 z132 z133 step132 (PivotSteps.append 6877 mask 23 4700 z133 z134 step133 (PivotSteps.append 6877 mask 23 4677 z134 z135 step134 (PivotSteps.append 6877 mask 23 4654 z135 z136 step135 (PivotSteps.append 6877 mask 23 4631 z136 z137 step136 (PivotSteps.append 6877 mask 23 4608 z137 z138 step137 (PivotSteps.append 6877 mask 23 4585 z138 z139 step138 (PivotSteps.append 6877 mask 23 4562 z139 z140 step139 (PivotSteps.append 6877 mask 24 4538 z140 z141 step140 (PivotSteps.append 6877 mask 24 4514 z141 z142 step141 (PivotSteps.append 6877 mask 24 4490 z142 z143 step142 (PivotSteps.append 6877 mask 24 4466 z143 z144 step143 (PivotSteps.append 6877 mask 24 4442 z144 z145 step144 (PivotSteps.append 6877 mask 24 4418 z145 z146 step145 (PivotSteps.append 6877 mask 24 4394 z146 z147 step146 (PivotSteps.append 6877 mask 25 4369 z147 z148 step147 (PivotSteps.append 6877 mask 25 4344 z148 z149 step148 (PivotSteps.append 6877 mask 25 4319 z149 z150 step149 (PivotSteps.append 6877 mask 25 4294 z150 z151 step150 (PivotSteps.append 6877 mask 25 4269 z151 z152 step151 (PivotSteps.append 6877 mask 25 4244 z152 z153 step152 (PivotSteps.append 6877 mask 25 4219 z153 z154 step153 (PivotSteps.append 6877 mask 26 4193 z154 z155 step154 (PivotSteps.append 6877 mask 26 4167 z155 z156 step155 (PivotSteps.append 6877 mask 26 4141 z156 z157 step156 (PivotSteps.append 6877 mask 26 4115 z157 z158 step157 (PivotSteps.append 6877 mask 26 4089 z158 z159 step158 (PivotSteps.append 6877 mask 26 4063 z159 z160 step159 (PivotSteps.append 6877 mask 27 4036 z160 z161 step160 (PivotSteps.append 6877 mask 27 4009 z161 z162 step161 (PivotSteps.append 6877 mask 27 3982 z162 z163 step162 (PivotSteps.append 6877 mask 27 3955 z163 z164 step163 (PivotSteps.append 6877 mask 27 3928 z164 z165 step164 (PivotSteps.append 6877 mask 28 3900 z165 z166 step165 (PivotSteps.append 6877 mask 28 3872 z166 z167 step166 (PivotSteps.append 6877 mask 28 3844 z167 z168 step167 (PivotSteps.append 6877 mask 28 3816 z168 z169 step168 (PivotSteps.append 6877 mask 28 3788 z169 z170 step169 (PivotSteps.append 6877 mask 29 3759 z170 z171 step170 (PivotSteps.append 6877 mask 29 3730 z171 z172 step171 (PivotSteps.append 6877 mask 29 3701 z172 z173 step172 (PivotSteps.append 6877 mask 29 3672 z173 z174 step173 (PivotSteps.append 6877 mask 29 3643 z174 z175 step174 (PivotSteps.append 6877 mask 30 3613 z175 z176 step175 (PivotSteps.append 6877 mask 30 3583 z176 z177 step176 (PivotSteps.append 6877 mask 30 3553 z177 z178 step177 (PivotSteps.append 6877 mask 30 3523 z178 z179 step178 (PivotSteps.append 6877 mask 31 3492 z179 z180 step179 (PivotSteps.append 6877 mask 31 3461 z180 z181 step180 (PivotSteps.append 6877 mask 31 3430 z181 z182 step181 (PivotSteps.append 6877 mask 32 3398 z182 z183 step182 (PivotSteps.append 6877 mask 32 3366 z183 z184 step183 (PivotSteps.append 6877 mask 32 3334 z184 z185 step184 (PivotSteps.append 6877 mask 33 3301 z185 z186 step185 (PivotSteps.append 6877 mask 33 3268 z186 z187 step186 (PivotSteps.append 6877 mask 33 3235 z187 z188 step187 (PivotSteps.append 6877 mask 34 3201 z188 z189 step188 (PivotSteps.append 6877 mask 34 3167 z189 z190 step189 (PivotSteps.append 6877 mask 34 3133 z190 z191 step190 (PivotSteps.append 6877 mask 35 3098 z191 z192 step191 (PivotSteps.append 6877 mask 35 3063 z192 z193 step192 (PivotSteps.append 6877 mask 35 3028 z193 z194 step193 (PivotSteps.append 6877 mask 36 2992 z194 z195 step194 (PivotSteps.append 6877 mask 36 2956 z195 z196 step195 (PivotSteps.append 6877 mask 37 2919 z196 z197 step196 (PivotSteps.append 6877 mask 37 2882 z197 z198 step197 (PivotSteps.append 6877 mask 38 2844 z198 z199 step198 (PivotSteps.append 6877 mask 38 2806 z199 z200 step199 (PivotSteps.append 6877 mask 39 2767 z200 z201 step200 (PivotSteps.append 6877 mask 39 2728 z201 z202 step201 (PivotSteps.append 6877 mask 40 2688 z202 z203 step202 (PivotSteps.append 6877 mask 40 2648 z203 z204 step203 (PivotSteps.append 6877 mask 41 2607 z204 z205 step204 (PivotSteps.append 6877 mask 42 2565 z205 z206 step205 (PivotSteps.append 6877 mask 42 2523 z206 z207 step206 (PivotSteps.append 6877 mask 43 2480 z207 z208 step207 (PivotSteps.append 6877 mask 44 2436 z208 z209 step208 (PivotSteps.append 6877 mask 45 2391 z209 z210 step209 (PivotSteps.append 6877 mask 46 2345 z210 z211 step210 (PivotSteps.append 6877 mask 46 2299 z211 z212 step211 (PivotSteps.append 6877 mask 47 2252 z212 z213 step212 (PivotSteps.append 6877 mask 48 2204 z213 z214 step213 (PivotSteps.append 6877 mask 49 2155 z214 z215 step214 (PivotSteps.append 6877 mask 51 2104 z215 z216 step215 (PivotSteps.append 6877 mask 52 2052 z216 z217 step216 (PivotSteps.append 6877 mask 53 1999 z217 z218 step217 (PivotSteps.append 6877 mask 55 1944 z218 z219 step218 (PivotSteps.append 6877 mask 56 1888 z219 z220 step219 (PivotSteps.append 6877 mask 58 1830 z220 z221 step220 (PivotSteps.append 6877 mask 60 1770 z221 z222 step221 (PivotSteps.append 6877 mask 62 1708 z222 z223 step222 (PivotSteps.append 6877 mask 64 1644 z223 z224 step223 (PivotSteps.append 6877 mask 66 1578 z224 z225 step224 (PivotSteps.append 6877 mask 69 1509 z225 z226 step225 (PivotSteps.append 6877 mask 72 1437 z226 z227 step226 (PivotSteps.append 6877 mask 76 1361 z227 z228 step227 (PivotSteps.append 6877 mask 80 1281 z228 z229 step228 (PivotSteps.append 6877 mask 85 1196 z229 z230 step229 (PivotSteps.append 6877 mask 92 1104 z230 z231 step230 (PivotSteps.append 6877 mask 99 1005 z231 z232 step231 (PivotSteps.append 6877 mask 109 896 z232 z233 step232 (PivotSteps.append 6877 mask 122 774 z233 z234 step233 (PivotSteps.append 6877 mask 142 632 z234 z235 step234 (PivotSteps.append 6877 mask 174 458 z235 z236 step235 (PivotSteps.append 6877 mask 240 218 z236 z237 step236 (PivotSteps.append 6877 mask 217 1 z237 z238 step237 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex6877

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7500 : BoundedSquare 12 25 :=
  LiftTwo.bounded 12 25 Ex7500.P 7749 Ex7500.ops (by decide) (by decide) Ex7500.check

theorem witness6877 : BoundedSquare 13 23 :=
  LiftTwo.bounded 13 23 Ex6877.P 7121 Ex6877.ops (by decide) (by decide) Ex6877.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness7500
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness6877
