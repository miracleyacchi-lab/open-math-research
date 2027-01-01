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
namespace Friedland.Binary.Ex7488
def P : Array Point := #[(6918,6463344,12716365),(7293,7056021,679216),(2122,16197813,8577767),(3981,6793668,15405416),(6421,13922622,5088744),(7929,7995971,6007072),(4780,14959584,15235607),(1790,8467241,2336626),(2309,2344546,12680291),(777,10374511,13411750),(2053,16563461,15263010),(4363,16488405,11830828),(6638,10098242,15135834),(1204,5203413,1656974),(5979,1237193,15080005),(6968,11475347,5539791),(3868,9392116,1689486),(2899,7284195,5304901),(5005,10744522,15317784),(1676,16216964,9269810),(3908,7427163,14517492),(4271,4370336,1044879),(6595,15409284,9205647),(7504,235581,1564843),(5896,14094392,6691149),(5819,13838603,13170916),(5474,10490220,19174),(5013,8280863,13892597),(7108,5589081,4092146),(5983,5456024,11805163),(7131,1056701,3205574),(7513,9521251,3719575),(1955,13477894,16232632),(1168,13475116,9109860),(3670,1530350,1349657),(8137,5369626,14681529),(4162,16743186,15650355),(4009,1829688,5057438),(4516,4883692,11854134),(1023,9184535,5582628),(6673,15472783,9064455),(1665,16170528,13412162),(4942,9180998,9858579),(2357,7465678,1537332),(4885,13387129,6457570),(2598,9657822,4061885),(2379,3084806,3177460),(6730,3132802,553186),(5020,16463478,11016917),(2131,7994864,1159059),(736,11387099,12710485),(1067,14709766,2509039),(7565,648298,14134138),(658,15068845,11732690),(7562,13914367,9069762),(5600,6564859,14057046),(5778,8800891,4624374),(4275,13616871,3951064),(6959,3610479,15016263),(5567,9895222,13845621),(7781,7036755,9725669),(2255,7559195,8265386),(5409,10757498,16714433),(5737,15383721,16482951),(6499,5995633,1381990),(2657,10280795,1935248),(3985,9849480,10572119),(2747,14178050,3194028),(1991,271943,12272353),(2221,1965188,11833527),(1807,6242135,13330891),(1397,5579031,7149295),(6684,1043417,1687915),(6416,2455488,14349933),(5716,3670412,758902),(6694,9627875,10640218),(7455,15712194,8962355),(4933,11418391,1241462),(219,2087820,10653531),(1545,10172671,13926535),(4719,2008157,6563405),(750,6209918,13989589),(8033,1946932,610558),(4961,363001,3264695),(7873,16285508,3103315),(5883,2078616,8040207),(1726,12199641,13434299),(501,15719734,11397555),(187,9130756,7140700),(5084,1702892,14024120),(2130,1174478,3704901),(590,10853613,5050975),(2870,7316018,3025233),(501,8449619,7837162),(323,10007357,1693178),(5729,16579835,6564526),(1634,4364312,6015560),(7409,12274183,7888919),(6868,15138153,15409572),(4668,2842474,11705415),(5511,3412733,16216000),(6287,973934,13231323),(5540,2654301,14183872),(1327,5743052,8883104),(2054,1966506,10012499),(7549,7420799,11167013),(1433,221523,7912562),(5582,6877072,15101140),(4663,14676788,8532895),(7517,5225197,10887298),(2926,6520335,14053623),(5388,4209952,2573840),(4593,11590083,208647),(3752,12441554,1326639),(2752,12398634,766660),(4460,4712438,2262200),(1968,12787035,15990857),(3948,5909365,10236378),(2359,11297836,6026397),(4836,15886444,14964330),(5192,14323958,10419941),(1085,12006101,5205930),(3179,12557510,6952781),(6791,10919164,1354310),(13,9975346,3226419),(5723,5610330,2685694),(1962,3742961,10693788)]
def ops : ℕ := 0x1fff8010007fff0000014010002003001c016009005003c01800e006804802001100c0054029fff00b805802602100d006403601d011007003c02000f809c046024012809805202801500ac05a02c01800c805c03101780e406603401a80d8074038fff80dc07a03b01f010007804702200fc08c0410210114086048024812c09804f025013409dfff02801440a405302a01580ae05b02e01600aa05903101680ba05e02f818c0c206403281980c006703401a40d606d03501b00e006e03781c80ea076039fffc0e207403c01dc0f207c03d01ec0fa08203f81f8100084040821c112085043020c111fff046822811808b048823812408f04a024c12c097048026813209804a826c13a09e050827c1380a505102801460a705202981520ad05582b81540af05a02a0165fff05602cc1600b105b82d416c0be05c02e81720bc05e82ec1840c006382fc1820c3fff83141880c806303281960cc067032419a0d006903601a60cf06883501ae0d506c83581ba0db06d03701bc0e107103801be0e507183a01d20e607383abffe0e407803ac1d80ed07883b81de0f207a03cc1ea0fe07b03e81f20f707d83e02040fc0807ffc1fe0fd080840c208109085041820a108086841c21610c087044022210f089846422a11208a045823611708c047424011c08d0478244121092049423ffff093048c24e12809484a825612c09684b825e13009904c426613509b84d026c13809d04e7ffe13c09d850027a13f0a084f82841430a2051428c1480a585282921470a7053029e1500a6854c2a21550aa05482ae1560ac05642b415c0ae85782b7fff0af85842c41630b205802ca1690b5059c2cc1680b585b42d81730b705d02de1710b805e02e5fff0ba85d82f417c0bc85ec2ee17d0c005f82fe1810c286183041890c2061c31018a0c1863c31a18c0c5864831c1900c9864432a1980cb065032e19afff866433819b0cf067433e1a00d086903461a20d3869434c1a80d506ac35a1a90d806bc36a1b1fff86cc3641ba0db06e03761b70da06fc3721bc0e186f437c1c10e007104821c20e307204801c9122890c484244123891849024a124893449624e0e5094bffe24c12789404a825312889604aa25612b89644b825a12d898c4c425e13089904ca25d1307ffc4be26713709a44cc26813689b04d426b13989bc4e027413909c44ea27713b09e04f227a13e09ec50027e13e8a104fe2821408a14506287145072fffe2881448a2c50c28c1468a4851c2911478a4c52a2961480a5c52829814e0a6453629a14e8a78541fff1518a9453e2a41538a845562a81510aa85522a61560ab45602ae1578ac45682b315c0ac856e2b615a8ae85782b915d8af457c2bf1610b10399fff1640b0c5822c01638b145922c61650b2c59a2cf1680b4c5a22cc1670b485aa2d416b8b585b7fff16c0b7c5b22dc1710b785c02e61728b685ba2e41740b8c5c22e71748bac5d82ed1770bc05d42f11778bd05e42f51798be85ec2ff17b8bec5f01cf17f0be7ffe3001810c0c5fa2fc1808c1060a3061838c2061230a1860c2c61c30f1880c4862230d189fffc62831618d0c6062e31918e0c7c63631518f0c8063a3211920c986443271928c8c6543281968ca465632c1978cc066233219a0cdc66632e0e90ce067433519b7ffc67633d19f0ce468034219e0d0467e3451a18d1868e3441a50d2469834b1a77ffc6a23481a68d3c6a43561a80d506b23571aa8d4c6b035a1ad8d706ba35f1b08d806bc3621b20d946cc3631b48dbc6d43671b40dac6d836d1b887346e036e1b97ffc6e63741bc8dd46f83761bc0ddc6f637f1bd0df86fa3801c10e047163831c20e2bffe3851c68e1870e3891c40e4872038c1c70e4471e3951ca0e4c72e3961cc8e6073439c1cd8e7873e39d1d00e8474a3a41d10ea07463a61d38eb03a03a91d70ea87563b11d6fffc7603b31d78ed07643b61da8edc7703ba1dd8ee477e3bc1de8ef8783fff1e10f0078a3c31e20f1878e3c81e68f247943cb1e70f4479e3cc1e90f407aa3d61e98f5c7b43d41ec0f6c7b23dc1ee8f787c03df1f08f947c61ce1f10f93ffe3e61f38fa07d23ea1f80fac7da3ef1fa0fd47e23f21fb0fe47f43f31fc0fec7fc3f71fefffc8004011fe0ffc804404203100c810409205903081440d207903882048020a1204904484242920c91248e243922c91048a24312349184120e8fffc922493248125492449724c126891e49924d925093a49c24b12789404a1251127c9464a4252929fffe4a625412a89524ac25792ac9604b625692c495c4b325912e096a4b425b92e89724bd25e12ec97c4c226092fc9804c3262931098c4c8208874fffe4c7265932499a4ce265133c9a04cc26893489a64d826a13589b24de26a93689ae4e026e136c9c9fff26f93749c24e327293989d04e927693889ce4ea27613b89e04ef27593c49e44f527a13cc9ee4f627d13e09fa4fc27c93ec9fc4ff28010583b1fff2819410a0c5022809414a10507284942ca1450c286943ca2250e2891440a2c51328b9450a2bfff28c9460a3651c28e9478a3451f2901484a4452429194a0a4a526294949ca5452c29594b8a6052f29894c8a6a52d29994d8a7053729c94d08261d4fff94e8a7853b29e94f8a8053f2a1150ca825452a41510a8c5472a5953ca9254c2a81538a9a5512a97ffca945532aa1554aac5582ab9564ab455b2af1570abe5662b09574ac65622b21594ac05692b395a8ad056c2b695acadc56f2b815ccae44150ea95d3ffe5752bd95c4aee5762bd15e4afc5802c395e0afa57c2bf9610b065822c41618b125812c51614b1858b2c69638b1ffff2c99644b305902c91670b285952cb166cb345992cb9678b3e5a12d01674b465a22d29690b4c5a72d416a4b545ab1f706bbffe5ae2d616b4b605b22d896d0b665af2da96e0b725b62db96ecb785be2dd16fcb805bd2e1170cb89fff2e3171cb825c82e51714b925cb2e6173cb9a5d22e71754ba05d72e8974cbb05d62ea1764bb45dc2ed977cbbc5dd2f39788bc65e12f290643affff20b9780bc85e92f597a8bd05ed2f717bcbcc5f22f817b0be25f32fa17d8bea5f82fb97e4bf84182ff17ebffe5fd2fd9804bfe6003011810c066053039820c0c60a3049834c1660f3071830c226103091850c2a61730b184cc3861830c986883a1d6fff986cc3a61f30f1888c4a620310988cc4c62831398bcc4862931598b8c5a63031518c8c6263331afffcc6e63431c18d8c7263c31d18ecc7a63e31f9900c846413219918c8864c3241928c966493279938c9a65132a1940cac6c03299b0cca441e0ef7ffcd846c13621b14d8e6c83681b24d9c6c63661b28d966cf3669b44da86d53691b4cdb26da36b1b5cdb9fff36f9b6cdbc6d836e9b84dcc6e43701b94dc46e33739ba8dd06ed3779ba4ddc6f13781bacde46f337a1bd8dd86f937b9bd4df665520d8767ffe6fa37c1bf4df86fe37f9c00e087013831c08e067053839c24e1470b3841c34e187123871c40e2271338b1c67ffe71438c1c3ce2a71a38d9c70e3a71e38b9c7ce447233901c90e427253949c98e507273951cace5a7323961cc4e6073332b90683b5fff3979cb8e6a73439b1ce4e6e73839d9cf0e7473d39f9d14e8074239f1d0ce8c7483a09d10e987473a5fffce9474d3a79d24ea074e3a99d44ea47553aa1d5ceba7593ab1d6ceb47583ae1d78ec075f3b09d88eca7633b21da0ecc7673b599648421e1fff9da4ed476c3b69dccee276f3b81db8ee47743bb1dd4ef47783bb9de4efe7803be1decefa77e3c11e0fffe7813c21e14f107873c31e24f1678d3c51e40f1878e3c89e4cf1e7923ca9e50f2e7983cc9e58f3479b3ce1e74f4279e3cf9e80cb44200edfffcf447a43d39ea4f547a33d29eacf4c7ae3d79ec0f507ac3d91ed4f5a7b33dd1ec4f6c7b73dcfffcf767b43dc1ef0f7a7c23df1f00f7e7c43e29f18f8e7c13e19f20f967cd3e61f28f927ce3e81f3cfa47d13ea9f50fac7d73e99f64fb065b2110788fb7fff3ed1f78fb87dd3f01f7cfc27e23f29f98fc67e73f21fa8fd87eb3f49fb4fe27ee3f79fa3ffe7f03f91fccfe87f63fb9fd4ff07f93fd1ffcff88063fda000ffa7fe4012005008805401a02101280a406201d01a80b407204101e81232e908c3c0811fffa05102681740b206103281a40da05503a81c40f208104281f411a08904a82741320a1048829fffa0a905c82f415a0b105a830418a0cd06c83241aa0e106e83941d20f906883d41da0fd088841423a0f1084840421a11508c84842499608481e34257ffd09884d425a13909e850428a1490aa85342a21610b4859432a16d0bc86042fa1890b885dfffa1910c2863434219d0dc86943821c90d686f43321cd0e886a438a1d50ec87843ba1f10f687a43ca1fd0fa88043f2205106882444a220cc24250eea219116884fffa22911a892447223112089144a225913a88f44ba24d12a899481a40120490144dfffd20e904482a42121290a483243921890b486a44521e914489a45d220918489246922a91948b246d23891d48f247d240923490a489130662213079bffffff494249124a92649524a524e92c496a4bd25c930498a4cd26892b49924d926a93749c24e7ffffff49d24f127a93f4a0a4f92809434a1251928e93b4a2a5112909494a5252d29a94e4a7a5412989574a8a5492aa9544a9a5712b08a0331909c3ce9594ad7ffd2bc95b4aea5812c495f4b0a5592c69644b325a12ca96b4b3a5c12d89694b525bd2dc96dfffa5c52e49764b9a5dd2f49744be25d52fe97b4bea5e12f297e4c026093029834c226193129854c8261d31098a4c6a62d31898f44d19808521e44c77ffd3229964c9265d32a99b4c9a6513309994cd267533e99c4d026793469a14d126a134a9a4fffa6993529ac4d526c135c9a74d5a6b53629af4d926cd3689b54db26dd3709bc4dca6ed3749bd4dfa7053809c24e1a6f938a9c44e3a288cd04280f42719393fff0f2a7213969cd4e527393989d24e7a74d3a29d54e827613ae9d64eca7753b49d44f0a76c3d29e5fffa7713c49de4f0277d3c69e94f227993ce9e84f5a7b13e29ed4f527b93de9f74f927cd3e09f64faa7e13f29f44fd27f114266421507abffe9fd4fda7fd4009fe500a81140ca07502a829404a09506280d416a08506a845424a0e50aa83d420a17509fffd428a1850b2865434a1b50e287543ea1e5122881442a23512a88944ca2751528a1452a2b51628b9460a2d518a8bd4668a433290ac3d6a32fffa8d146ea3651c28e946aa3d51da8f9478a39520a90147ea42521a915488a46523a925491fff525292d49aa4c527293d4a0a5152aa9494a8a56529a9654aea5852da9714b4a5d52f29954c8a5f531a9814c2a66533a9894d2a6845199988581ecfffa9b14d4a6e537a9ad4e2a6d53a29c14e4a7653aa9cd4eea7853ca9e94faa7e53da9f14fea82fffaa05506a805422a1950ea88542aa29512a8c5472a2d51ea93546aa41524a9154a2a5552ca9754c2a65534a9c54faa8553aa9b5502294cce42d0f6fffd54aa9e551aa8954eaa95532aa1554aa4555aab555eab05592ac555cab355b2ad5568ab755c7ffd572aba55dab01578abe561aaf5582ac25632afd592ac45642b29596acc567ab355a0ace5692b455a6ad556cab595a8ad856bab6d15066921e07f1681fff5702b79688ada570ad05684b435a42d1568eb465a52d25696b4d5a62d3d6a0b525a72d596a6b575ac7ffd6a2b545ad2d6d6aab5d5b0ad716b2b5e5afad8d6c0b625b2ad916ccb675b42db16d2b6d5b5ada96dcb6f5b82dc95ba8a933510c03e0b715b9fffd6eeb745baade56f0b765beade96f8b815bdae01708b7e5c12dfd71cb835c3ae15715fff5c42e19712b8b5c62e4571ab8f5c82e49726b965caae51736b975cc2e79732b9a5ce2e75740ba25cfae8d748ba15d3ae95752ae445319ac85c1ee5d42e9bffebaa5d6aead758bb05dbaec9766baf5d8aeb9774bb45daaee576cbbb5de2ef5770bbe5dfaf11780bc15e17ffd78cbc35e3af15790bca5e4af2d79abcc5e7af397a0bd15e92f4d7aabd65ea2f697b0bd75eeaf797b8bd9562a214c8a4050e2af817c2bdb5effffd7c6be25f22f9d7ccbe55f52fa17d6be95f7afb17dabf55f8afc17e4bee5f9afd97e8bf7fffafe57f4bf85fdaff57fcbfc5ffb00580ec006013011806c08602b019816c096053039818c0f606b045826c126082b8914e66c21787bfffec1460b22ad82ac1860bb071834c1d60db06583ec2060f3095842c2361530a184cc24614b0ad159fff613b0b9844c2c616b0bd860c3261a30c5872c3361fb0d586ec3661c30e987ac3e61db101882c3c623b119884c4362231155c68af33710e03f0c48fffb125896c4a626313989ec5262831358a2c55629b1658acc5762a31618bec5a62f316d8b8c6062eb197ffec64630b1898c6c68634b1998d4c6c636b19d8d6c6e639b1bd8e0c7163931d18eac7663c31dd8f2c7a63db1f58f8ae645519c08641f2fffb1f98fec80640b211904c89641b21590cc876443229916c8d647b231920c8e649324d922c94fffb25592ec9664c3269932c9b64eb27d938ca064f3289946ca5653b285948cab65332a195acae65532a5962cb2657b2d9960cb4572a2b4ce44390fcfffd958cb365ab2dd970cba65cb2f1976cbd65f330197ecc1661330d988cc5663331d994cc866633399a4cc9fffb32d9a0ccf666b3559a2cd8669b3519accd966db39d9aecdd66e33699c0cde66fb3899cace4670b38d9ccce8674aba116266d21887c5160cea675fffd9dacee677b3cd9e0cf167a33d59e4cf867cb3dd9eccfa67fb3f19f6d0267f33f7ffed0045c3405a08d03684b415a16d086863435a0cd116853449a1cd1068a344da2cd0f68ab45da32d1868d3485a3ad206c0b4895ce8b233c10ec3f7fff6c03609b06d886c33615b08d876c63625b16d8e6c83629b1ad8f6c9b645b28d926ccb685b2bfff6cb3669b38d986ceb67db36d976d1b679b48da06d13695b4eda86d536a5b56daf6d336b1b60dae6d6b6c5b64db66dcb6dda46aec45719c4882201fffb6cda48d1b6dab6d1b7adc06dd36f1b70dbe6e136edb7edc16e3b711b92dc56e1b721b8cdcafffb495b96dcd68f373db9cdcc6e9b741ba2dd26ea375dbb0dda6eab759bb2ddb6eeb77dbb8de06f0b789bbcde76f1b791bcad29574a2e4cf243a0fd349dbd0dea6f37ffdbd2deb6f737b5bdedf06fab7c5be8df66f937b1beedf36fd37edbf0df96fe3499bfdfff6feb801c04dff7023805c06e057033829c20e08703b825c1ce0b7063835c1ee11709385dc26e1470ab861c32e1a697abad17867c21f07fbffe67a70b386dc38e1d70fb881c3ce21711388dc4ae24713b8a1c52e2a71338b5c5ee2b71738d0cfce2cfffb8c5c64e3371b38c1c6ae3871bb8e5c74e3b71e38f9c7ae3f7203905c88e4b721b909c8ee457233921c92e4c72534a15da8bb33e90f43fa89e727b943ffee4d7273945ca4e5372bb955ca8e5a72b3961cb2e5b72f3975cbee617303989cd08ba732b98dcdbfff72e3999cd4e64735b9cdcd8e67737b9b9ce0e7273db9a5ceae77738b9d1cf2e76740b9f1cf0e7a73eb9f9a38adc44e19708381dc7407ffdd04e7f741ba11d0ae877443a19d1ee897453a2dd1ce8c746ba45d24e977483a69d2ce9374cfffdd28e9574eba61d36e9c74f3a7dd42ea27503a8dd48ea5753ba99d56ea97543ab1d5cead7553abdd64eb47583ae5d6ed2a5772300cf64401007ffdd62eb6759bae1d74eb575f3aedd78ebf75ebb01d84ec4760bb1dd86ec57633b21d98ecb764bb2bffeece7693b41d9eecd769bb59daaed7768bb51db8ed976c3b6ddb4ee476ebb79dbeee0773bb99dc6ee8770bb89dd2eea695aba917c67f21f87ffffeee5776bbaddd8eee777bbc1de4ef1779bbd1deaef677bbbeddf0ef977e3be9dfcefd7813c05dfef047807ffde06f06783bc15e16f08786bc41e1cf0c784bc3de28f0a78d3c59e24f11789bc61e36f1978f3c71e2ef1d78fb4b15de8b333790cc3e7fff7903c91e42f22792bc99e50f29791bc9de5cf2a7993cade60f2f796bcc5e68f3879b3ce5e6af3379d3d05e76f3cfffbcf5e80f4379fbcdde84f447a43d15e94f4b7a4bd55e98f4d7a7bd39ea0f517a93d4deacf607aa3d19a0eac7443991c80e1c77ac3d5fffef617b13d91ec6f657e13f01f8af687e23f05f8efc67e5bf21f92fcd7e73f0df94fcffffbf31fa2fd07ebbf4dfa4fd57ea3f59fb0fd97ee3f69fb6fde7eebf7dfc2fe27f23f81fc6fe57f33f9dfd0fea7f5bfb1ed4d3057822fcd00445102fffd5e4fe97f6bfc5a5afee7f83fc9fdeff47f9bfd5ffaff77fb3fe9ff0ff97fe4005ff6fff7ff7ffd5fb000699400a009003804401a00b00a804c03600f00b807403202100f809c04a02301480ac05a03301780c407e036f676972bc517a681221880e03901d7acfffe035020810c08a04901e812c09e04702b81340b2051029816c0aa05d02f81a40c3fff03181ac0c9eb5037819c0da07303a81e40ee07103d81f40fe083040821410e08b044824412608d047825412e0a704c7b5b4c55f08c4342111040904d7b34147fff04f82741420a905282b415e0ab05982c41720b505e82dc1760c506182fc1820c8f69fffc18e0cb06983341a20cf06a83641ae0db06e83841be0eb072839c1c60e907983b41e20ef07c83dc1fa0f507f83ebdb5a72afb4609a08884202fffc20a1070818404216111084843c226115086845c23211b090847c23a1230938494256129098fffc26a12d09784ec26613f09b84e428614109e851429214b0a685542a61470ab853c2a21590ae857c2b61630b0859c2d1ef2d3857ca30cd0e447103fffe1650b985b42f21770b585c42dde7d0ba85f42f61830bf861430218b0c4861c31a18f0c98647ffe1950cb8664335e8f0d0867433e1a30d5869434e1b10d486bc3661ad0da86dc3721bb0df86f438a1c10e3870c39e1d4f7269dabe918c685223081a1d3fff877c3961cd0e487443ae1dd0ec87843b61e30f287a43da1f10f387bc3d61f50f987dc3f21fbfff87f43fe201101881440e20f10c882442220d10d882c426217110887c43a22310a889c44a22911588bc45a23311c7b634e95fe8c53431124413fff88fc46223511b88ec48e24112288f449e249125890c4aa25112b89344be25912989844b626312efffc4da26513389a44e226b13a89e44e626f13b89f44fe2851408a2450e28d1478a0c52229314c8a7451629514d8a7bdb9a78afc4611a3889c20efffc52e2a11548a93dbe2a31538aac55a2b51588abc5662bf15d8af45722c11618b1c56e2cf164fffbdc22c51658b4c5aa2e11668b445ae2db1728b8c5ce2e91768bbc5d62f117a8bcc5ee2fd17c8bec60a3071808c2c5fdee2d3f57f2338d124501087ffd600d4089ec60630d1848c3c6223191898c5c63e32918a8c6c80e4032009024822405205903ac05a7bfff8c7483a413206905464241720c909483641f210908c85242721690ac85e43d21890d486643721c90ec882322f786a1ac0918e68a225082a327221fffc87d60b22291248a244722691548be44b22b91848b644f22e918c8a646723291fc8d3ffeb068cb48b246b23891b48de47323b91ec8ea47d24091e490a483243923491648f244924492649b24a925c93a4991977bd35096128cc3419130418d41fffc94249f252928c95a4ab254929c95e4b925d92c49664b725f92d49824bd262931c9864c9fff69f49964cd26793449b64d326a937c9ba4d9270935c9da4e5271939c9d24eb27793c49ea4f927b93ec9fa4f327f8cabdf9a8cb034641a20890208fffca02503282941ca1250b286943c6625112899454a2e51928d9484a3a51f2919494a4e5292968c97ffe52f29594cca6a53129b94e4a7e53d2a194eca825452a3953ca925512a59534aaa5572ac954cace55b2ae957c665ef8d45583a324d204521097ffcd2519a8d04ac25632b295acad256d2ba95dcade5712bd95f4ae65792bf960cb0a5812c4961fffe3492c5963197a58f16e9644b2e59d2c99654b3259f2cd9684b4a5ab2d196a4b5e5b12d696d4b4e5b72d996ecb7a342f7b6a22c111a068c2288847ffef7f96fcb825c32dc9714b925c72e69754b965d12e9973cbae5d92ed9774bca5e32f0977cbd7ffef7d979cbda5e92f897d4bde5f32fb97ecc0660530097e4bfa5ff303982cc1a6133049844c2a61930b983cc366231a37c2b51d6148d734b915c42ffff987c6763393109874c566293139894c5e62d31898ccc6a63732298ecc7263d31f991cc9a6491a5990cc8264bfff993c5be65132b9964cbe65332a9974cc6661337996ccca66d33499c4cce67733599d4ce667b33e8cdbd6da3eadf44f997c83e1df8d34cf3fff1a29a04d1268533f9a2cd066873479a44d2a68d3499a7cd2e69d34c9a6cd466a1352fffc6a23713549ab4d4e6af35a9ac4d566b93599aecd6e6bd35f9b04d8e6c53619b34d926cf3659b44daa6d336b9b6469df00d52588a344d504681147ffe6dd3709b6cdc66df3739bacdca6f13779bb4dd26f53799bdcdf26fb37e9bfce067053809c1fffe7153849c44e1670f3869c4ce2e71938d9c74e4a72138f9c9ce4672b3989cb4e6a7373999d04e7273b39f9d24e7a352f816a42c411a6693229884d610f829d4fffe7433a29d2ce9a7473aa9d6ceba74f3a89d84ebe7633b39db4eca76f3b59dc4ee561dfff9da4ef9f073ba9decef27773bf9e44f027873cc9e7cf267953cba20510e883442a23511288b448a25511e79b1aa7c335296288d43489150429fff4652c323754498cf512e79d44ca26d13a8a144fa28d14a8a7454a2ad1668b745da2d517a8b1fff4692c4a3591b99e9d1728c3460a2fd18e8c9462a32d19a8d146aa36d1a68cf46ca38d1ae8eb470a3951ce8e93d08ddbe1dad0b2a4741aa88d422a7c4cf467a93e0fffcf5a8ed477a3d51e68f147ca3dd20e8fb484a3f51fe901488a40d20a90b4897c24f4bfff3e19ebcf8a91b48aa45d23291f491a475242925493a4a525692d497a4d5272933498a4dd2769434a39f1c6f1f10d4b585a32cd1644b105bd727abfff7c5cf6294d4a2a52d2929514a7a5052aa9534afa5652ae95b4b0a5752c69654b4a5ccf91f19fffa59bd767b54b5a5dd2f29714bda5f52ea9814bfa60d30a9874c5a62531a98f4c9a64532a9974cda694f9a37cf8a6a4ac3519a68d22688369a13e9fffd3329a94d1a69d35a9ab4d8a6bd3669b54dca6dd37a9bb4dfa70d3829c74e4a72d38bfff3e5a7553ae9d14e9a78d3ca9e74eca76d3ba9df4f0a7a53d69f14f7a7d53da9f34fba7e540a9fb501a80540e7cf1bd7c7353962c8d634a115842cf90fffc70a381505a83d412785509a83542aa1150ca87d42ea2750da88d44aa1d510a8cd47aa29fff7c946fe35f5159f5d46aa3151ba8e5476a3f520a90d48aa4d523a93d496a51529a9254aaa5752da9654c6a613e88e0be45a9ab1846c1a608b02186a8cfea7f1fffa9954cea6d535a9a54dea7953ea9c54e6a7753da9fd4eaa83540aa4550aa895439f67ffda995459ecd526a9554caa5d53aa9b54faa9d54aaa1555aa8d552aaf558aab5566ab755caad5586abb5609f7c745f28d53589a354d2a45510afffe3891c3ab1558eacb5689f5559aacf569ab55592ad956bab6d5beadd570ab955c6aeb573abc7ffe3971c59fe55e6ae957aabed5f2af7580abfd61aafd581ac1561eb07590ac8d616b09588ac5564ab13593ac5cfe638cf8d6ab2c5d1b269622c8867ffe85678ace5eb29596acbd66ab31599acdd656b3959dacf567eb455a0ad45686b495a9ad6d6abffef939fdd6b2b615aead5a15eb5f5b2ad9d6d2b6b5c0ad8d6eab715c5ae1571ab89682ae5d706b875c7ae4d7227db1d77d4b5656508e935491a4453fff9fecffa801403ad2d6e6d07688ade5a02d0b681b435a1ed17689b425a2ad1968eb46da42d1ffff9ffd0067e35ca9e0d73eba3693b48da6ed316a1b4cda6ad3969db505a7ed4769eb515a92d516a6c785ac2b9b4058e53e5daa0b1b46d9a648b621b8d8fffeb7b5ccad1d762ba55bbadbd6daba15ceaead776bb55d9aedd77abb95dfaf0d78abc15e7fffd78ebcd1b0af257cebcb5d4adf569ab19576aaf551aa5d516a7f539a99d4b6a4f521a8dd456b52daa6d4f608a0147a1f36d6b595a3acd5646b115fffe80d5e9b5a4f6ebe96abaf85aca3916b1b5bdaced6b6bab5b5ae2d738ddb5e5af6d816bbb5f4733fff5f5af94f768116cab055afed836c3b645b26d996cdb65db3ad9f6d1b685b4adab8d9b6a5b4edad6d9af8d0523a0f956aaac691b469a22d0869a67fff8cfc6ae7b96d8b705b9adcb6d7b6ddbaadc36e4b715b8edd38c1c615b9f1876e8c62e36a3a4d54b767ffe3a76f1b75cf7addd6f3b76dbc2ddf8d8b7c5beedfb6feb7ce3731bd8f2c6de3031e38dfb7e57da7ed1ad7b9b4d95ec8b633990d83edfff9e257e6df51e9afbdbfebff701b815c02e09703b82dc1ae0f70bb84dc46e118e0b8963d31ebfff8ea57f2c137109e2dc4ec17717b8c5c7ae2d714b8adc66e3971bb8edc8321190ac79e38b189909c905c6ac1f4098f53ea1ad2b294761ab08d822cfffd012c1b638b065c7ee47721b94dca2e5972ab975caee5b72fb9863dae63734c7be3871f190bb077ffe815612b99dcdabd1732b9cdcd6e6f738ba0dd1ae85743ba25d02e8f745ba6dd26e97748ba563e6e9d639a08c759f2cd5758aa370d3645c10e4fbae993f0fffcfcae9f753bad5d46eb1759bae5d6f21990ec86e43f221921c91e48b251924c92d04282b750fffdd96ebb75e9ca5d8aec775fbb9dd9b1f98e4c8a649b271939c94e4471f78e3c636c632d1760b08cfce35cf7469a2bd116867421a07d3fff58daf535aaec3613bb25dc6ee1767bb95dd2eed778bbadde6eef77bbbeddeaef977ebc1ddffffed58b0a5e26f1778db085e3ef11790ac75e2af19780bb55d4ae75722b855bcadb56c2b555a4b24f969bc758568511ec7d5b5b165a8ea35691b445bfffa05d05abd773bbb5dda2f25791bc15e52f2b796bd05e4ef317a2bd0deaef497a5bd1de9af59fffa095032f4f7a8bd4d866f5d7aabdc5f06f65797bc0ddbaead73eb935c3aded6deb635abad2d93acb65f42c2f4138f5bea9adeb2c4769abc8de22fbd6d86fffe8efa14dee6f797bbc645ef6f757e8c63e33f1938ccc65e32b19b8ced81e343603b00fffd062ed3621bdfdf010db799bf5df0ef7d7c2be95f1f2d596bd9863eb1cd92bc896cc76397d3d826542fad618a15c7b9f5ad6e59723b8d5c46e11746d236dfffaeb2bcef9361cbc35f22c477c4c89df52f9792cc9de4f327d7cada664f7289940d8cc7556331d9fffd882f8b5fbb115f1afa37d8beae3f6fb9951cb6eccf22b8e5c8b64b7669b1dd82ec6f2857e9b124fd2364f7569aabd516a67521a87d7ffe69c7ce506af5f92abed5ec2f63616bebdecf27f941bdb63fb287953dbeedf3697952da4ed21f5ffffb1299dafb342abeddfb6fd97eabf7645f0018ffca3e39f751954cb764bf695b32d8d6c0b6f5980c0c58f683b1d87cc357163a8dd34e917443b1c98edfffebdb79bbcd57e2f3d956afedf7728d945cac65572b3957cae6d37759b78dd56de77531edfffc736c4d628cb857eafbd7efcb7e00b2e39b0cc2e783331b7bcfc6dfb391b4ed9b6c7b60dbabd145fc2c754178ee3e75ab6b1c46f1a788bc21efffd80563d7f1ae9e57f1d1407bf95f3b2e57f3cc3660b303974cad6e5b66bb94dc9ee4b723b90597fffe859627bfa5902fef7f8c00e00f231948c80656f75d975dd6e60f701930da86ce3641b08dcae61300d629a0e4769f32d5d58fa37cd3e45f10fd8eec8763ec025fdb2ed960bfce5cffff989c02e62331599add866737b3bdcdec6f6b7e5bf1df87ffeca17f5b15e01ebfd80ac0466772bb999cd8e66f3f3bdbce4eecb735b82cf0ed4b675b22d856fcf42181bb20d0b63e4fae6b92cc91e46b223908cbfff3c6a176033017978c0d607b341834cd0e6cb36bbcacda6e633679b6de2ef13787bc2de0ef03fff80dc104fd70333c7cc3e0c33cf99fcdbe73f3ffbf4deee8a775fb97dbfe84769fb37d8fec1f78fa70c18d8fe8631f17d635b56628f135891c4462fb2fffe0cf33d81ccdce72b0659cdc1b67333979d0def6747791bf7de370377ebbf6e057027811fffc08e135eed81dc1ae57b3499e5cdc68573fb9d2dfcef7f793bb1dccee074ebb51d9cec87613c0ed16e196cab4308f7bec1ae0b304781ac08e0230c1157bb049fff9d5e07f047821c97662f3459a3cd3ef837c3bf8e05efeb84bc0fe11f08b843c20bf0506f01f651c1be78bfff848c25e7eb3a9a12e086ff37c5bccdda6e73709a72daa6cf3649b0ce1368ab04b5ec9d645b1e58cec55621b0c583ec0d67ffdabd1c7b0d5feb07162acc7663334b9a6db6673b6d5b69db46d9f6cdb65db26d8f6c5b61db07ffdab51ceb16590b351809c2567933f9a14e1270337f7be3de5eecf737b83d3a6d4f677b23d85edaf459862b2950be3e0fb46b8acd11e86b423a08d283d62ecde674ffff977cc6d8f33217fbd0bf04f84fc2ce14f10387fc3ee1ef0f3877c3ae1cf0e2865fffcf1d91f0c7600ceb66ef3f7a13d15f0a3825bfddf26f3776bb9ddc2edb76abb3dd92ec37883a73c26594e8331dd7d0b57d6428e13509184443fffc0846cdf3d83cc1360a738198fcdf66f7409a03cdd6807401a47cff6917489a43d216907480fb1fffe0a236b7e1d3be1270c1a30d0c680b3d19d5cdfe6ab32597acb1652b26591ac8163ab1a5c2dd2460eacaf4228ef3e69ac2b224711a888c4222fffdf89f3f645bf1e0e701d812befe0fb07b841c1de10f09d850c27e19b0fb861c3de1eb0f3878fffbe8ac8d864c2c6103055817bff5f9ef9f7b7bcfde1eedf757b9fdc9ee1f6f7b6fdb1ed5f697e0a68670f9654a19c7cdf66d73599a3ccd66473119fffec89a1ad0b610b40ba1ca0fe877437be5e3a70af855c71e22f1bf8ddc6de3671af8d5c69e347ffe8439e6b2b619f3b1a1ed17681b48dc43e17705b7fdbe6de76edb73db86db76d5b67db26d8771d74ed87eb2450d23eafb56ba2cd51ea6b523a88d6c09fffb0ed96b04f9c2c17e76b3d3a2fd18e8cb4c7a62d30e9834bfa5ed2ee9734b7a5ad2ce962c05fffb25611ac3da78c2a692b467a20d0467ab3b79c3cd5e64f2f7963ca5e4cf237903c75e34f8e1a66c3fd9668411e07d035816408e035011804411f4c2ae11ffff9ebcf961473e19efcf767b73d9a07d3d682f551aa7d536a97549aa3d516a87541fff8efe1ab10183fd38e997497a34d11682b3e99dcce266b332997ccb2653326991cc8263b31a9c72d55614ac5f4368fb3ed9aecb3647b1ad88ec2366bafffec9b630bf360af4499d7cf9f10b8edc44e45f22b823c88e43f21b90bc84e41f20b903c80fffb58ac0d658c2b6943501868e3c69a3891c30e0c70037d1bd0ddc6e83711b70dac6d03651b10e46eac310564ca1c47e1f70d7859c23e0d7047811c7fff0d3a4cd26e1b74a5a49e3068d788dc5de2e716f8b5c59e2c715f8adc55e2a714f8a5c51e286207447a36fffe14f49da6be44f1df4f3c47e17f05f7ffbe7de7eedf73fb87db7ed5f67fb27d87f17b55386bb18cfde36ef7769babdd16e67721b87defff816b2dffff02785ec2ce22310f886c42e21310789ac4ce26312f896c4ae253127892c48e242c69fffc4561c30b9844c166052ff97e4be65ed2f39784bb65d52e79724b865bd2db96c4b565a53921a38c5059828491e17d235916488e43521190449fff8f2580f05d86ed27e953951c8fe477297919ca3e517287941c9fe4f7277939c9be4d7267931fff8f159770b589bd55e9f7923c73e30f127863c15e00efa77a3bb9dd0ee276e3b59da0eca7623ca7d29e1bec0b4358fdbeedaf6b3b47d9aec8f623bfffd8cb4c9a7bd1d69ab8f3cc0e5272fb97bcbce5df2eb973cb8e5bf2db96bcb4e59f2cb963cb0fffe83347962dd366ab794dc92e3d718b895c32e0cf00b7d5bd2ddd6e8b715b72dad6d0b655b12e6169fb13b65ea1e47f1f78d7c59e23f0d7847c11e7ffdebd3dfd426a0f505857d4c687f52da95d4a6a4f525a91d486a3f51da8dd466a2f515a89d447fff0d940dd573d7f4ffa67d28e8df443a09cf8e7673839a9cc8e5e72c3949c98e4672038e9c68f17f52f89eb2e50de3eefb76bbacdd1ee6b723b88dffff64eb1ad9f2c9365fb30d9e2cef676b3ad9d2ce7672b38d9c2cdf66eb36d9b2cd766ab34d9a3fff662b25d8dec3f607af7d75eb7f5a7ac7d5deabf547a97d45e9ff4e7a67d2de93f487a37d15f835a9ac38d9e68731f97dcb5e56728f935c91e4473fffa076227599a3bd6568e7591ac7d636b17589ac3d616b07581abfd5f6af7579abbd5d6ae757143bc4e7fff559a9cd3e69b74aba3dd12e8373eb9ddce2e6b732b97dcb2e53726b91dc82e3b71abca9d65e23ec9f40f8e7be3da9eb0f4679a3c89e20fc39e1cbfff88cc45e23b1438b8c5be2db16b8b4c59e2cb1638b0c57e2bb15b8acc55e2ab1538a8fffe27f11b875c2ee11705b815bfedf96f9b7b5bcede16edb755b9edc96e1b6f5b6edb16d5b695e5feabf17567aa1d47e9f74d7a59d23e8d7447a11d7fff53bab2d5a6acf955d09e84741fa0dd05e82740fa05d01e8073ff9fdcfde7e73ef9f5cf9e7c7fff503ac9d34ea67983cade4af1f78cbc4de1af07780bbeddeaeef774bb8ddbaed7768bb2dd8af4375638b9b3ed0f63fafbd6beacf51fa6bd23e88f70effffe7ae1d2c67cf2e78f3c39dfceee76f3b39d7ceae74f3a39cfce6e72f3939c7ce2e70f383179fffe8658db0edcc4e5672538f9c64e2670d3839c04df66f53779ba4dc66dd36b9b44d966c539e9ab5c52599284d1e67d3359964c8e6353119844d67bffff4f7a798bbe8574e7a71d37e9b74d7a69d33e9974c7a61d2fe9774b7a59d2be9574a7a51fffb33743b9ed8a2e6372bb92dc7ee33713b86dc1ee036fbb7adbbedd36e3b6edb5eda36cbb62dd3ad66e2f6cfd43e8ff3ef9afcb3e47f1af88fc23efffe29b50bae4d4deb8b5c3ae0d6feb7b5bbadcd6deb6b5b3ad8d6beb5b5abad4d69eb4b5a3ad0c5f7fff59dab6d4f6a1b4dda56d1f689b41d9f6cef671b35d996cbf659b29d936c8f641b1dd8d6e62eb9714b665a12c795f4ad65592a394d4a465112ffff5fdafdd7e6bef5f5af9d7c6bdf5edaf5d7a6bcf5e5af1d786bbf5ddaedd766baf5d5ae9d747fff5cdacfd5bea7f50fa6fd2be8ff44fa0fcfbe77f38f9afccbe5ff2cf94fc9be47f20f8efc6bf4fb5ff8bfb3fd0fe3fefbf6bfacfd1fe6bf23f88ff0bfcdee6ef373fffcdae6cf3639afcd6e6af3539a7cd2e68f34399fccee66f333997ccae64f323a77fffe85f3cf0b7cc3e55f24f8f7c63e25f0cf837c03df5ef4f777ba3dc5edcf6b7b43d95ec4f9b7ae3c51d98e8471e37d1b58d6468e3351918c447fffe937497a49d23e917487a41d1fe8f7477a39d1be8d7467a31d17e8b7457a29d13e897447a21d3fffff43f9efcdfe63f2bf92fc7fe33f13f86fc1fe03efbf7afbbfdd3ee3f6efb5fda3ecbf62fd27d73e29eccf4278f3be9daceb274739a9c8ce227
open Friedland.Binary.PivotSteps
def mask := geometric 7488 7747
def z0 : State := (groupRows 7488 61 (row 13 24 24 P) 127 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7488 mask 12 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7488 mask 12 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7488 mask 12 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7488 mask 12 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7488 mask 12 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7488 mask 12 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7488 mask 12 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7488 mask 12 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7488 mask 12 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7488 mask 12 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7488 mask 12 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7488 mask 12 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7488 mask 12 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7488 mask 12 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7488 mask 12 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7488 mask 12 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7488 mask 12 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7488 mask 12 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7488 mask 12 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7488 mask 12 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7488 mask 12 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7488 mask 12 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7488 mask 12 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7488 mask 12 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7488 mask 12 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7488 mask 12 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7488 mask 12 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7488 mask 12 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7488 mask 12 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7488 mask 12 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7488 mask 12 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7488 mask 12 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7488 mask 12 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7488 mask 12 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7488 mask 12 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7488 mask 12 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7488 mask 12 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7488 mask 12 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7488 mask 12 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7488 mask 12 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7488 mask 12 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7488 mask 12 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7488 mask 12 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7488 mask 12 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7488 mask 13 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7488 mask 13 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7488 mask 13 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7488 mask 13 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7488 mask 13 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7488 mask 13 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7488 mask 13 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7488 mask 13 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7488 mask 13 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7488 mask 13 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7488 mask 13 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7488 mask 13 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7488 mask 13 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7488 mask 13 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7488 mask 13 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7488 mask 13 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7488 mask 13 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7488 mask 13 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7488 mask 13 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7488 mask 13 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7488 mask 13 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7488 mask 13 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7488 mask 13 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7488 mask 13 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7488 mask 13 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7488 mask 13 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7488 mask 13 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7488 mask 13 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7488 mask 13 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7488 mask 13 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7488 mask 13 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7488 mask 13 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7488 mask 13 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7488 mask 13 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7488 mask 13 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7488 mask 13 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7488 mask 13 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7488 mask 13 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7488 mask 13 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7488 mask 13 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7488 mask 13 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7488 mask 13 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7488 mask 13 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7488 mask 13 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7488 mask 13 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7488 mask 13 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7488 mask 13 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7488 mask 13 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7488 mask 13 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7488 mask 13 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7488 mask 13 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7488 mask 13 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7488 mask 13 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7488 mask 13 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7488 mask 13 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7488 mask 13 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7488 mask 13 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7488 mask 13 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7488 mask 13 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7488 mask 13 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7488 mask 13 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7488 mask 13 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7488 mask 13 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7488 mask 13 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7488 mask 13 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7488 mask 13 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7488 mask 13 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7488 mask 13 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7488 mask 13 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7488 mask 13 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7488 mask 13 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7488 mask 13 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7488 mask 13 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7488 mask 13 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7488 mask 13 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7488 mask 13 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7488 mask 13 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7488 mask 13 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7488 mask 13 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7488 mask 13 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7488 mask 13 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7488 mask 13 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7488 mask 14 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7488 mask 14 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7488 mask 14 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7488 mask 14 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7488 mask 14 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7488 mask 14 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7488 mask 14 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7488 mask 14 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7488 mask 14 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7488 mask 14 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7488 mask 14 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7488 mask 14 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7488 mask 14 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7488 mask 14 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7488 mask 14 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7488 mask 14 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7488 mask 14 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7488 mask 14 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7488 mask 14 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7488 mask 14 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7488 mask 14 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7488 mask 14 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7488 mask 14 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7488 mask 14 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7488 mask 14 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7488 mask 14 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7488 mask 14 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7488 mask 14 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7488 mask 14 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7488 mask 14 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7488 mask 14 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7488 mask 14 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7488 mask 14 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7488 mask 14 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7488 mask 14 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7488 mask 14 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7488 mask 14 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7488 mask 14 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7488 mask 14 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7488 mask 14 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7488 mask 14 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7488 mask 14 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7488 mask 14 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7488 mask 14 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7488 mask 14 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7488 mask 14 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7488 mask 14 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7488 mask 14 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7488 mask 14 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7488 mask 14 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7488 mask 14 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7488 mask 14 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7488 mask 14 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7488 mask 14 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7488 mask 14 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7488 mask 14 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7488 mask 14 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7488 mask 14 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7488 mask 14 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7488 mask 14 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7488 mask 14 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7488 mask 14 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7488 mask 14 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7488 mask 14 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7488 mask 14 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7488 mask 14 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7488 mask 15 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7488 mask 15 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7488 mask 15 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7488 mask 15 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7488 mask 15 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7488 mask 15 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7488 mask 15 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7488 mask 15 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7488 mask 15 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7488 mask 15 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7488 mask 15 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7488 mask 15 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7488 mask 15 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7488 mask 15 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7488 mask 15 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7488 mask 15 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7488 mask 15 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7488 mask 15 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7488 mask 15 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7488 mask 15 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7488 mask 15 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7488 mask 15 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7488 mask 15 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7488 mask 15 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7488 mask 15 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7488 mask 15 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7488 mask 15 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7488 mask 15 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7488 mask 15 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7488 mask 15 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7488 mask 15 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7488 mask 15 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7488 mask 15 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7488 mask 15 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7488 mask 15 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7488 mask 15 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7488 mask 15 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7488 mask 15 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7488 mask 15 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7488 mask 15 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7488 mask 15 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7488 mask 15 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7488 mask 15 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7488 mask 15 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7488 mask 15 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7488 mask 15 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7488 mask 15 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7488 mask 15 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7488 mask 15 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7488 mask 15 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7488 mask 15 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7488 mask 15 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7488 mask 15 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7488 mask 15 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7488 mask 16 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7488 mask 16 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7488 mask 16 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7488 mask 16 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7488 mask 16 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7488 mask 16 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7488 mask 16 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7488 mask 16 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7488 mask 16 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7488 mask 16 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7488 mask 16 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7488 mask 16 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7488 mask 16 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7488 mask 16 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7488 mask 16 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7488 mask 16 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7488 mask 16 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7488 mask 16 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7488 mask 16 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7488 mask 16 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7488 mask 16 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7488 mask 16 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7488 mask 16 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7488 mask 16 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7488 mask 16 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7488 mask 16 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7488 mask 16 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7488 mask 16 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7488 mask 16 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7488 mask 16 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7488 mask 16 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7488 mask 16 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7488 mask 16 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7488 mask 16 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7488 mask 16 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7488 mask 16 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7488 mask 16 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7488 mask 16 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7488 mask 16 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7488 mask 16 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7488 mask 16 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7488 mask 16 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7488 mask 16 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7488 mask 16 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7488 mask 16 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7488 mask 16 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7488 mask 17 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7488 mask 17 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7488 mask 17 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7488 mask 17 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7488 mask 17 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7488 mask 17 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7488 mask 17 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7488 mask 17 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7488 mask 17 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7488 mask 17 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7488 mask 17 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7488 mask 17 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7488 mask 17 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7488 mask 17 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7488 mask 17 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7488 mask 17 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7488 mask 17 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7488 mask 17 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7488 mask 17 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7488 mask 17 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7488 mask 17 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7488 mask 17 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7488 mask 17 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7488 mask 17 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7488 mask 17 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7488 mask 17 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7488 mask 17 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7488 mask 17 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7488 mask 17 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7488 mask 17 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7488 mask 17 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7488 mask 17 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7488 mask 17 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7488 mask 17 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7488 mask 17 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7488 mask 17 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7488 mask 18 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7488 mask 18 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7488 mask 18 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7488 mask 18 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7488 mask 18 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7488 mask 18 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7488 mask 18 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7488 mask 18 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7488 mask 18 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7488 mask 18 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7488 mask 18 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7488 mask 18 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7488 mask 18 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7488 mask 18 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7488 mask 18 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7488 mask 18 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 7488 mask 18 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 7488 mask 18 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 7488 mask 18 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 7488 mask 18 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 7488 mask 18 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 7488 mask 18 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 7488 mask 18 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 7488 mask 18 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 7488 mask 18 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 7488 mask 18 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 7488 mask 18 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 7488 mask 18 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 7488 mask 18 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 7488 mask 18 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 7488 mask 18 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 7488 mask 18 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 7488 mask 19 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 7488 mask 19 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 7488 mask 19 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 7488 mask 19 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 7488 mask 19 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 7488 mask 19 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 7488 mask 19 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 7488 mask 19 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 7488 mask 19 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 7488 mask 19 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 7488 mask 19 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 7488 mask 19 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 7488 mask 19 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 7488 mask 19 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 7488 mask 19 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 7488 mask 19 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 7488 mask 19 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 7488 mask 19 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 7488 mask 19 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 7488 mask 19 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 7488 mask 19 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 7488 mask 19 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 7488 mask 19 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 7488 mask 19 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 7488 mask 19 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 7488 mask 19 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 7488 mask 19 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 7488 mask 19 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 7488 mask 20 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 7488 mask 20 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 7488 mask 20 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 7488 mask 20 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 7488 mask 20 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 7488 mask 20 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 7488 mask 20 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 7488 mask 20 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 7488 mask 20 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 7488 mask 20 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 7488 mask 20 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 7488 mask 20 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 7488 mask 20 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 7488 mask 20 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 7488 mask 20 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 7488 mask 20 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 7488 mask 20 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 7488 mask 20 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 7488 mask 20 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 7488 mask 20 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 7488 mask 20 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 7488 mask 20 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 7488 mask 21 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 7488 mask 21 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 7488 mask 21 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 7488 mask 21 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 7488 mask 21 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 7488 mask 21 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 7488 mask 21 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 7488 mask 21 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 7488 mask 21 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 7488 mask 21 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 7488 mask 21 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 7488 mask 21 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 7488 mask 21 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 7488 mask 21 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 7488 mask 21 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 7488 mask 21 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 7488 mask 21 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 7488 mask 21 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 7488 mask 21 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 7488 mask 21 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 7488 mask 22 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 7488 mask 22 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 7488 mask 22 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 7488 mask 22 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 7488 mask 22 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 7488 mask 22 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 7488 mask 22 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 7488 mask 22 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 7488 mask 22 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 7488 mask 22 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 7488 mask 22 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 7488 mask 22 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 7488 mask 22 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 7488 mask 22 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 7488 mask 22 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 7488 mask 22 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 7488 mask 22 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 7488 mask 22 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 7488 mask 23 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 7488 mask 23 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 7488 mask 23 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 7488 mask 23 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 7488 mask 23 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 7488 mask 23 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 7488 mask 23 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 7488 mask 23 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 7488 mask 23 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 7488 mask 23 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 7488 mask 23 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 7488 mask 23 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 7488 mask 23 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 7488 mask 23 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 7488 mask 23 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 7488 mask 23 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 7488 mask 24 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 7488 mask 24 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 7488 mask 24 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 7488 mask 24 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 7488 mask 24 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 7488 mask 24 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 7488 mask 24 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 7488 mask 24 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 7488 mask 24 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 7488 mask 24 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 7488 mask 24 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 7488 mask 24 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 7488 mask 24 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 7488 mask 24 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 7488 mask 25 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 7488 mask 25 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 7488 mask 25 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 7488 mask 25 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 7488 mask 25 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 7488 mask 25 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 7488 mask 25 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 7488 mask 25 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 7488 mask 25 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 7488 mask 25 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 7488 mask 25 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 7488 mask 25 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 7488 mask 26 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 7488 mask 26 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 7488 mask 26 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 7488 mask 26 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 7488 mask 26 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 7488 mask 26 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 7488 mask 26 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 7488 mask 26 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 7488 mask 26 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 7488 mask 26 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 7488 mask 27 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 7488 mask 27 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 7488 mask 27 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 7488 mask 27 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 7488 mask 27 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 7488 mask 27 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 7488 mask 27 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 7488 mask 27 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 7488 mask 27 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 7488 mask 27 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 7488 mask 28 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 7488 mask 28 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 7488 mask 28 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 7488 mask 28 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 7488 mask 28 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 7488 mask 28 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 7488 mask 28 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 7488 mask 28 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 7488 mask 29 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 7488 mask 29 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 7488 mask 29 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 7488 mask 29 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 7488 mask 29 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 7488 mask 29 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 7488 mask 29 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 7488 mask 29 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 7488 mask 30 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 7488 mask 30 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 7488 mask 30 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 7488 mask 30 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 7488 mask 30 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 7488 mask 30 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 7488 mask 31 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 7488 mask 31 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 7488 mask 31 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 7488 mask 31 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 7488 mask 31 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 7488 mask 31 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 7488 mask 31 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 7488 mask 31 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 7488 mask 32 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 7488 mask 32 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 7488 mask 32 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 7488 mask 32 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 7488 mask 32 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 7488 mask 32 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 7488 mask 33 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 7488 mask 33 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 7488 mask 33 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 7488 mask 33 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 7488 mask 34 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 7488 mask 34 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 7488 mask 34 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 7488 mask 34 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 7488 mask 34 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 7488 mask 34 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 7488 mask 35 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 7488 mask 35 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 7488 mask 35 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 7488 mask 35 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 7488 mask 36 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 7488 mask 36 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 7488 mask 36 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 7488 mask 36 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 7488 mask 37 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 7488 mask 37 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 7488 mask 37 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 7488 mask 37 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 7488 mask 38 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 7488 mask 38 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 7488 mask 38 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 7488 mask 38 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 7488 mask 39 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 7488 mask 39 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 7488 mask 40 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 7488 mask 40 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 7488 mask 40 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 7488 mask 40 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 7488 mask 41 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 7488 mask 41 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 7488 mask 42 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 7488 mask 42 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 7488 mask 43 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 7488 mask 43 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 7488 mask 43 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 7488 mask 43 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 7488 mask 44 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 7488 mask 44 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 7488 mask 45 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 7488 mask 45 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 7488 mask 46 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 7488 mask 46 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 7488 mask 47 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 7488 mask 47 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 7488 mask 48 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 7488 mask 48 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 7488 mask 50 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 7488 mask 50 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 7488 mask 51 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 7488 mask 51 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 7488 mask 52 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 7488 mask 52 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 7488 mask 54 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 7488 mask 54 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 7488 mask 56 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 7488 mask 56 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 7488 mask 57 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 7488 mask 57 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 7488 mask 60 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 7488 mask 60 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 7488 mask 62 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 7488 mask 62 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 7488 mask 64 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 7488 mask 64 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 7488 mask 67 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 7488 mask 67 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 7488 mask 71 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 7488 mask 71 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 7488 mask 74 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 7488 mask 74 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 7488 mask 79 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 7488 mask 79 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 7488 mask 85 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 7488 mask 85 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 7488 mask 91 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 7488 mask 91 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 7488 mask 100 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 7488 mask 100 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 7488 mask 112 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 7488 mask 112 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 7488 mask 128 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 7488 mask 128 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z317 : State := eval% ((advance 7488 mask 154 z316).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step316 : advance 7488 mask 154 z316 = some z317 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z318 : State := eval% ((advance 7488 mask 204 z317).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step317 : advance 7488 mask 204 z317 = some z318 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z319 : State := eval% ((advance 7488 mask 270 z318).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step318 : advance 7488 mask 270 z318 = some z319 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7488 mask 1 z319 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 13 24 24 127 P 7745 ops=true :=
  PivotSteps.verify_of_pass 13 24 24 127 P 7745 ops (by decide) (by decide)
    (PivotSteps.append 7488 mask 12 7733 z0 z1 step0 (PivotSteps.append 7488 mask 12 7721 z1 z2 step1 (PivotSteps.append 7488 mask 12 7709 z2 z3 step2 (PivotSteps.append 7488 mask 12 7697 z3 z4 step3 (PivotSteps.append 7488 mask 12 7685 z4 z5 step4 (PivotSteps.append 7488 mask 12 7673 z5 z6 step5 (PivotSteps.append 7488 mask 12 7661 z6 z7 step6 (PivotSteps.append 7488 mask 12 7649 z7 z8 step7 (PivotSteps.append 7488 mask 12 7637 z8 z9 step8 (PivotSteps.append 7488 mask 12 7625 z9 z10 step9 (PivotSteps.append 7488 mask 12 7613 z10 z11 step10 (PivotSteps.append 7488 mask 12 7601 z11 z12 step11 (PivotSteps.append 7488 mask 12 7589 z12 z13 step12 (PivotSteps.append 7488 mask 12 7577 z13 z14 step13 (PivotSteps.append 7488 mask 12 7565 z14 z15 step14 (PivotSteps.append 7488 mask 12 7553 z15 z16 step15 (PivotSteps.append 7488 mask 12 7541 z16 z17 step16 (PivotSteps.append 7488 mask 12 7529 z17 z18 step17 (PivotSteps.append 7488 mask 12 7517 z18 z19 step18 (PivotSteps.append 7488 mask 12 7505 z19 z20 step19 (PivotSteps.append 7488 mask 12 7493 z20 z21 step20 (PivotSteps.append 7488 mask 12 7481 z21 z22 step21 (PivotSteps.append 7488 mask 13 7468 z22 z23 step22 (PivotSteps.append 7488 mask 13 7455 z23 z24 step23 (PivotSteps.append 7488 mask 13 7442 z24 z25 step24 (PivotSteps.append 7488 mask 13 7429 z25 z26 step25 (PivotSteps.append 7488 mask 13 7416 z26 z27 step26 (PivotSteps.append 7488 mask 13 7403 z27 z28 step27 (PivotSteps.append 7488 mask 13 7390 z28 z29 step28 (PivotSteps.append 7488 mask 13 7377 z29 z30 step29 (PivotSteps.append 7488 mask 13 7364 z30 z31 step30 (PivotSteps.append 7488 mask 13 7351 z31 z32 step31 (PivotSteps.append 7488 mask 13 7338 z32 z33 step32 (PivotSteps.append 7488 mask 13 7325 z33 z34 step33 (PivotSteps.append 7488 mask 13 7312 z34 z35 step34 (PivotSteps.append 7488 mask 13 7299 z35 z36 step35 (PivotSteps.append 7488 mask 13 7286 z36 z37 step36 (PivotSteps.append 7488 mask 13 7273 z37 z38 step37 (PivotSteps.append 7488 mask 13 7260 z38 z39 step38 (PivotSteps.append 7488 mask 13 7247 z39 z40 step39 (PivotSteps.append 7488 mask 13 7234 z40 z41 step40 (PivotSteps.append 7488 mask 13 7221 z41 z42 step41 (PivotSteps.append 7488 mask 13 7208 z42 z43 step42 (PivotSteps.append 7488 mask 13 7195 z43 z44 step43 (PivotSteps.append 7488 mask 13 7182 z44 z45 step44 (PivotSteps.append 7488 mask 13 7169 z45 z46 step45 (PivotSteps.append 7488 mask 13 7156 z46 z47 step46 (PivotSteps.append 7488 mask 13 7143 z47 z48 step47 (PivotSteps.append 7488 mask 13 7130 z48 z49 step48 (PivotSteps.append 7488 mask 13 7117 z49 z50 step49 (PivotSteps.append 7488 mask 13 7104 z50 z51 step50 (PivotSteps.append 7488 mask 13 7091 z51 z52 step51 (PivotSteps.append 7488 mask 13 7078 z52 z53 step52 (PivotSteps.append 7488 mask 13 7065 z53 z54 step53 (PivotSteps.append 7488 mask 13 7052 z54 z55 step54 (PivotSteps.append 7488 mask 13 7039 z55 z56 step55 (PivotSteps.append 7488 mask 13 7026 z56 z57 step56 (PivotSteps.append 7488 mask 13 7013 z57 z58 step57 (PivotSteps.append 7488 mask 13 7000 z58 z59 step58 (PivotSteps.append 7488 mask 13 6987 z59 z60 step59 (PivotSteps.append 7488 mask 13 6974 z60 z61 step60 (PivotSteps.append 7488 mask 13 6961 z61 z62 step61 (PivotSteps.append 7488 mask 13 6948 z62 z63 step62 (PivotSteps.append 7488 mask 14 6934 z63 z64 step63 (PivotSteps.append 7488 mask 14 6920 z64 z65 step64 (PivotSteps.append 7488 mask 14 6906 z65 z66 step65 (PivotSteps.append 7488 mask 14 6892 z66 z67 step66 (PivotSteps.append 7488 mask 14 6878 z67 z68 step67 (PivotSteps.append 7488 mask 14 6864 z68 z69 step68 (PivotSteps.append 7488 mask 14 6850 z69 z70 step69 (PivotSteps.append 7488 mask 14 6836 z70 z71 step70 (PivotSteps.append 7488 mask 14 6822 z71 z72 step71 (PivotSteps.append 7488 mask 14 6808 z72 z73 step72 (PivotSteps.append 7488 mask 14 6794 z73 z74 step73 (PivotSteps.append 7488 mask 14 6780 z74 z75 step74 (PivotSteps.append 7488 mask 14 6766 z75 z76 step75 (PivotSteps.append 7488 mask 14 6752 z76 z77 step76 (PivotSteps.append 7488 mask 14 6738 z77 z78 step77 (PivotSteps.append 7488 mask 14 6724 z78 z79 step78 (PivotSteps.append 7488 mask 14 6710 z79 z80 step79 (PivotSteps.append 7488 mask 14 6696 z80 z81 step80 (PivotSteps.append 7488 mask 14 6682 z81 z82 step81 (PivotSteps.append 7488 mask 14 6668 z82 z83 step82 (PivotSteps.append 7488 mask 14 6654 z83 z84 step83 (PivotSteps.append 7488 mask 14 6640 z84 z85 step84 (PivotSteps.append 7488 mask 14 6626 z85 z86 step85 (PivotSteps.append 7488 mask 14 6612 z86 z87 step86 (PivotSteps.append 7488 mask 14 6598 z87 z88 step87 (PivotSteps.append 7488 mask 14 6584 z88 z89 step88 (PivotSteps.append 7488 mask 14 6570 z89 z90 step89 (PivotSteps.append 7488 mask 14 6556 z90 z91 step90 (PivotSteps.append 7488 mask 14 6542 z91 z92 step91 (PivotSteps.append 7488 mask 14 6528 z92 z93 step92 (PivotSteps.append 7488 mask 14 6514 z93 z94 step93 (PivotSteps.append 7488 mask 14 6500 z94 z95 step94 (PivotSteps.append 7488 mask 14 6486 z95 z96 step95 (PivotSteps.append 7488 mask 15 6471 z96 z97 step96 (PivotSteps.append 7488 mask 15 6456 z97 z98 step97 (PivotSteps.append 7488 mask 15 6441 z98 z99 step98 (PivotSteps.append 7488 mask 15 6426 z99 z100 step99 (PivotSteps.append 7488 mask 15 6411 z100 z101 step100 (PivotSteps.append 7488 mask 15 6396 z101 z102 step101 (PivotSteps.append 7488 mask 15 6381 z102 z103 step102 (PivotSteps.append 7488 mask 15 6366 z103 z104 step103 (PivotSteps.append 7488 mask 15 6351 z104 z105 step104 (PivotSteps.append 7488 mask 15 6336 z105 z106 step105 (PivotSteps.append 7488 mask 15 6321 z106 z107 step106 (PivotSteps.append 7488 mask 15 6306 z107 z108 step107 (PivotSteps.append 7488 mask 15 6291 z108 z109 step108 (PivotSteps.append 7488 mask 15 6276 z109 z110 step109 (PivotSteps.append 7488 mask 15 6261 z110 z111 step110 (PivotSteps.append 7488 mask 15 6246 z111 z112 step111 (PivotSteps.append 7488 mask 15 6231 z112 z113 step112 (PivotSteps.append 7488 mask 15 6216 z113 z114 step113 (PivotSteps.append 7488 mask 15 6201 z114 z115 step114 (PivotSteps.append 7488 mask 15 6186 z115 z116 step115 (PivotSteps.append 7488 mask 15 6171 z116 z117 step116 (PivotSteps.append 7488 mask 15 6156 z117 z118 step117 (PivotSteps.append 7488 mask 15 6141 z118 z119 step118 (PivotSteps.append 7488 mask 15 6126 z119 z120 step119 (PivotSteps.append 7488 mask 15 6111 z120 z121 step120 (PivotSteps.append 7488 mask 15 6096 z121 z122 step121 (PivotSteps.append 7488 mask 15 6081 z122 z123 step122 (PivotSteps.append 7488 mask 16 6065 z123 z124 step123 (PivotSteps.append 7488 mask 16 6049 z124 z125 step124 (PivotSteps.append 7488 mask 16 6033 z125 z126 step125 (PivotSteps.append 7488 mask 16 6017 z126 z127 step126 (PivotSteps.append 7488 mask 16 6001 z127 z128 step127 (PivotSteps.append 7488 mask 16 5985 z128 z129 step128 (PivotSteps.append 7488 mask 16 5969 z129 z130 step129 (PivotSteps.append 7488 mask 16 5953 z130 z131 step130 (PivotSteps.append 7488 mask 16 5937 z131 z132 step131 (PivotSteps.append 7488 mask 16 5921 z132 z133 step132 (PivotSteps.append 7488 mask 16 5905 z133 z134 step133 (PivotSteps.append 7488 mask 16 5889 z134 z135 step134 (PivotSteps.append 7488 mask 16 5873 z135 z136 step135 (PivotSteps.append 7488 mask 16 5857 z136 z137 step136 (PivotSteps.append 7488 mask 16 5841 z137 z138 step137 (PivotSteps.append 7488 mask 16 5825 z138 z139 step138 (PivotSteps.append 7488 mask 16 5809 z139 z140 step139 (PivotSteps.append 7488 mask 16 5793 z140 z141 step140 (PivotSteps.append 7488 mask 16 5777 z141 z142 step141 (PivotSteps.append 7488 mask 16 5761 z142 z143 step142 (PivotSteps.append 7488 mask 16 5745 z143 z144 step143 (PivotSteps.append 7488 mask 16 5729 z144 z145 step144 (PivotSteps.append 7488 mask 16 5713 z145 z146 step145 (PivotSteps.append 7488 mask 17 5696 z146 z147 step146 (PivotSteps.append 7488 mask 17 5679 z147 z148 step147 (PivotSteps.append 7488 mask 17 5662 z148 z149 step148 (PivotSteps.append 7488 mask 17 5645 z149 z150 step149 (PivotSteps.append 7488 mask 17 5628 z150 z151 step150 (PivotSteps.append 7488 mask 17 5611 z151 z152 step151 (PivotSteps.append 7488 mask 17 5594 z152 z153 step152 (PivotSteps.append 7488 mask 17 5577 z153 z154 step153 (PivotSteps.append 7488 mask 17 5560 z154 z155 step154 (PivotSteps.append 7488 mask 17 5543 z155 z156 step155 (PivotSteps.append 7488 mask 17 5526 z156 z157 step156 (PivotSteps.append 7488 mask 17 5509 z157 z158 step157 (PivotSteps.append 7488 mask 17 5492 z158 z159 step158 (PivotSteps.append 7488 mask 17 5475 z159 z160 step159 (PivotSteps.append 7488 mask 17 5458 z160 z161 step160 (PivotSteps.append 7488 mask 17 5441 z161 z162 step161 (PivotSteps.append 7488 mask 17 5424 z162 z163 step162 (PivotSteps.append 7488 mask 17 5407 z163 z164 step163 (PivotSteps.append 7488 mask 18 5389 z164 z165 step164 (PivotSteps.append 7488 mask 18 5371 z165 z166 step165 (PivotSteps.append 7488 mask 18 5353 z166 z167 step166 (PivotSteps.append 7488 mask 18 5335 z167 z168 step167 (PivotSteps.append 7488 mask 18 5317 z168 z169 step168 (PivotSteps.append 7488 mask 18 5299 z169 z170 step169 (PivotSteps.append 7488 mask 18 5281 z170 z171 step170 (PivotSteps.append 7488 mask 18 5263 z171 z172 step171 (PivotSteps.append 7488 mask 18 5245 z172 z173 step172 (PivotSteps.append 7488 mask 18 5227 z173 z174 step173 (PivotSteps.append 7488 mask 18 5209 z174 z175 step174 (PivotSteps.append 7488 mask 18 5191 z175 z176 step175 (PivotSteps.append 7488 mask 18 5173 z176 z177 step176 (PivotSteps.append 7488 mask 18 5155 z177 z178 step177 (PivotSteps.append 7488 mask 18 5137 z178 z179 step178 (PivotSteps.append 7488 mask 18 5119 z179 z180 step179 (PivotSteps.append 7488 mask 19 5100 z180 z181 step180 (PivotSteps.append 7488 mask 19 5081 z181 z182 step181 (PivotSteps.append 7488 mask 19 5062 z182 z183 step182 (PivotSteps.append 7488 mask 19 5043 z183 z184 step183 (PivotSteps.append 7488 mask 19 5024 z184 z185 step184 (PivotSteps.append 7488 mask 19 5005 z185 z186 step185 (PivotSteps.append 7488 mask 19 4986 z186 z187 step186 (PivotSteps.append 7488 mask 19 4967 z187 z188 step187 (PivotSteps.append 7488 mask 19 4948 z188 z189 step188 (PivotSteps.append 7488 mask 19 4929 z189 z190 step189 (PivotSteps.append 7488 mask 19 4910 z190 z191 step190 (PivotSteps.append 7488 mask 19 4891 z191 z192 step191 (PivotSteps.append 7488 mask 19 4872 z192 z193 step192 (PivotSteps.append 7488 mask 19 4853 z193 z194 step193 (PivotSteps.append 7488 mask 20 4833 z194 z195 step194 (PivotSteps.append 7488 mask 20 4813 z195 z196 step195 (PivotSteps.append 7488 mask 20 4793 z196 z197 step196 (PivotSteps.append 7488 mask 20 4773 z197 z198 step197 (PivotSteps.append 7488 mask 20 4753 z198 z199 step198 (PivotSteps.append 7488 mask 20 4733 z199 z200 step199 (PivotSteps.append 7488 mask 20 4713 z200 z201 step200 (PivotSteps.append 7488 mask 20 4693 z201 z202 step201 (PivotSteps.append 7488 mask 20 4673 z202 z203 step202 (PivotSteps.append 7488 mask 20 4653 z203 z204 step203 (PivotSteps.append 7488 mask 20 4633 z204 z205 step204 (PivotSteps.append 7488 mask 21 4612 z205 z206 step205 (PivotSteps.append 7488 mask 21 4591 z206 z207 step206 (PivotSteps.append 7488 mask 21 4570 z207 z208 step207 (PivotSteps.append 7488 mask 21 4549 z208 z209 step208 (PivotSteps.append 7488 mask 21 4528 z209 z210 step209 (PivotSteps.append 7488 mask 21 4507 z210 z211 step210 (PivotSteps.append 7488 mask 21 4486 z211 z212 step211 (PivotSteps.append 7488 mask 21 4465 z212 z213 step212 (PivotSteps.append 7488 mask 21 4444 z213 z214 step213 (PivotSteps.append 7488 mask 21 4423 z214 z215 step214 (PivotSteps.append 7488 mask 22 4401 z215 z216 step215 (PivotSteps.append 7488 mask 22 4379 z216 z217 step216 (PivotSteps.append 7488 mask 22 4357 z217 z218 step217 (PivotSteps.append 7488 mask 22 4335 z218 z219 step218 (PivotSteps.append 7488 mask 22 4313 z219 z220 step219 (PivotSteps.append 7488 mask 22 4291 z220 z221 step220 (PivotSteps.append 7488 mask 22 4269 z221 z222 step221 (PivotSteps.append 7488 mask 22 4247 z222 z223 step222 (PivotSteps.append 7488 mask 22 4225 z223 z224 step223 (PivotSteps.append 7488 mask 23 4202 z224 z225 step224 (PivotSteps.append 7488 mask 23 4179 z225 z226 step225 (PivotSteps.append 7488 mask 23 4156 z226 z227 step226 (PivotSteps.append 7488 mask 23 4133 z227 z228 step227 (PivotSteps.append 7488 mask 23 4110 z228 z229 step228 (PivotSteps.append 7488 mask 23 4087 z229 z230 step229 (PivotSteps.append 7488 mask 23 4064 z230 z231 step230 (PivotSteps.append 7488 mask 23 4041 z231 z232 step231 (PivotSteps.append 7488 mask 24 4017 z232 z233 step232 (PivotSteps.append 7488 mask 24 3993 z233 z234 step233 (PivotSteps.append 7488 mask 24 3969 z234 z235 step234 (PivotSteps.append 7488 mask 24 3945 z235 z236 step235 (PivotSteps.append 7488 mask 24 3921 z236 z237 step236 (PivotSteps.append 7488 mask 24 3897 z237 z238 step237 (PivotSteps.append 7488 mask 24 3873 z238 z239 step238 (PivotSteps.append 7488 mask 25 3848 z239 z240 step239 (PivotSteps.append 7488 mask 25 3823 z240 z241 step240 (PivotSteps.append 7488 mask 25 3798 z241 z242 step241 (PivotSteps.append 7488 mask 25 3773 z242 z243 step242 (PivotSteps.append 7488 mask 25 3748 z243 z244 step243 (PivotSteps.append 7488 mask 25 3723 z244 z245 step244 (PivotSteps.append 7488 mask 26 3697 z245 z246 step245 (PivotSteps.append 7488 mask 26 3671 z246 z247 step246 (PivotSteps.append 7488 mask 26 3645 z247 z248 step247 (PivotSteps.append 7488 mask 26 3619 z248 z249 step248 (PivotSteps.append 7488 mask 26 3593 z249 z250 step249 (PivotSteps.append 7488 mask 27 3566 z250 z251 step250 (PivotSteps.append 7488 mask 27 3539 z251 z252 step251 (PivotSteps.append 7488 mask 27 3512 z252 z253 step252 (PivotSteps.append 7488 mask 27 3485 z253 z254 step253 (PivotSteps.append 7488 mask 27 3458 z254 z255 step254 (PivotSteps.append 7488 mask 28 3430 z255 z256 step255 (PivotSteps.append 7488 mask 28 3402 z256 z257 step256 (PivotSteps.append 7488 mask 28 3374 z257 z258 step257 (PivotSteps.append 7488 mask 28 3346 z258 z259 step258 (PivotSteps.append 7488 mask 29 3317 z259 z260 step259 (PivotSteps.append 7488 mask 29 3288 z260 z261 step260 (PivotSteps.append 7488 mask 29 3259 z261 z262 step261 (PivotSteps.append 7488 mask 29 3230 z262 z263 step262 (PivotSteps.append 7488 mask 30 3200 z263 z264 step263 (PivotSteps.append 7488 mask 30 3170 z264 z265 step264 (PivotSteps.append 7488 mask 30 3140 z265 z266 step265 (PivotSteps.append 7488 mask 31 3109 z266 z267 step266 (PivotSteps.append 7488 mask 31 3078 z267 z268 step267 (PivotSteps.append 7488 mask 31 3047 z268 z269 step268 (PivotSteps.append 7488 mask 31 3016 z269 z270 step269 (PivotSteps.append 7488 mask 32 2984 z270 z271 step270 (PivotSteps.append 7488 mask 32 2952 z271 z272 step271 (PivotSteps.append 7488 mask 32 2920 z272 z273 step272 (PivotSteps.append 7488 mask 33 2887 z273 z274 step273 (PivotSteps.append 7488 mask 33 2854 z274 z275 step274 (PivotSteps.append 7488 mask 34 2820 z275 z276 step275 (PivotSteps.append 7488 mask 34 2786 z276 z277 step276 (PivotSteps.append 7488 mask 34 2752 z277 z278 step277 (PivotSteps.append 7488 mask 35 2717 z278 z279 step278 (PivotSteps.append 7488 mask 35 2682 z279 z280 step279 (PivotSteps.append 7488 mask 36 2646 z280 z281 step280 (PivotSteps.append 7488 mask 36 2610 z281 z282 step281 (PivotSteps.append 7488 mask 37 2573 z282 z283 step282 (PivotSteps.append 7488 mask 37 2536 z283 z284 step283 (PivotSteps.append 7488 mask 38 2498 z284 z285 step284 (PivotSteps.append 7488 mask 38 2460 z285 z286 step285 (PivotSteps.append 7488 mask 39 2421 z286 z287 step286 (PivotSteps.append 7488 mask 40 2381 z287 z288 step287 (PivotSteps.append 7488 mask 40 2341 z288 z289 step288 (PivotSteps.append 7488 mask 41 2300 z289 z290 step289 (PivotSteps.append 7488 mask 42 2258 z290 z291 step290 (PivotSteps.append 7488 mask 43 2215 z291 z292 step291 (PivotSteps.append 7488 mask 43 2172 z292 z293 step292 (PivotSteps.append 7488 mask 44 2128 z293 z294 step293 (PivotSteps.append 7488 mask 45 2083 z294 z295 step294 (PivotSteps.append 7488 mask 46 2037 z295 z296 step295 (PivotSteps.append 7488 mask 47 1990 z296 z297 step296 (PivotSteps.append 7488 mask 48 1942 z297 z298 step297 (PivotSteps.append 7488 mask 50 1892 z298 z299 step298 (PivotSteps.append 7488 mask 51 1841 z299 z300 step299 (PivotSteps.append 7488 mask 52 1789 z300 z301 step300 (PivotSteps.append 7488 mask 54 1735 z301 z302 step301 (PivotSteps.append 7488 mask 56 1679 z302 z303 step302 (PivotSteps.append 7488 mask 57 1622 z303 z304 step303 (PivotSteps.append 7488 mask 60 1562 z304 z305 step304 (PivotSteps.append 7488 mask 62 1500 z305 z306 step305 (PivotSteps.append 7488 mask 64 1436 z306 z307 step306 (PivotSteps.append 7488 mask 67 1369 z307 z308 step307 (PivotSteps.append 7488 mask 71 1298 z308 z309 step308 (PivotSteps.append 7488 mask 74 1224 z309 z310 step309 (PivotSteps.append 7488 mask 79 1145 z310 z311 step310 (PivotSteps.append 7488 mask 85 1060 z311 z312 step311 (PivotSteps.append 7488 mask 91 969 z312 z313 step312 (PivotSteps.append 7488 mask 100 869 z313 z314 step313 (PivotSteps.append 7488 mask 112 757 z314 z315 step314 (PivotSteps.append 7488 mask 128 629 z315 z316 step315 (PivotSteps.append 7488 mask 154 475 z316 z317 step316 (PivotSteps.append 7488 mask 204 271 z317 z318 step317 (PivotSteps.append 7488 mask 270 1 z318 z319 step318 lastStep)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7488

namespace Friedland.Binary.Ex7436
def P : Array Point := #[(276,38198626,56870316),(1644,51256048,4235028),(523,7913391,33248086),(1559,30164835,31691842),(1335,25475547,52930329),(430,6298811,32739507),(59,59949492,56087247),(799,29042507,40764474),(1562,51483078,141335),(1426,29889429,17873142),(1478,53809657,15351973),(1211,63436043,6860349),(1847,21302343,2052860),(46,1707643,43590304),(1109,617733,63025234),(1805,25582184,46069152),(444,65031218,28327764),(1487,1948895,35408611),(455,51251107,29386139),(1924,33273397,37101779),(478,23199563,15493192),(1387,14682147,51066339),(942,63904044,19446915),(1898,1442150,27929363),(1716,61489828,37343018),(1889,43103646,6710905),(381,42235159,66608461),(1483,57710035,19890423),(248,49871729,22326796),(1835,48417999,65313854),(1457,33608099,62843464),(1981,28327122,34072328),(1700,61081486,44983446),(389,20358717,19069613),(1204,65327218,59222164),(1023,56787348,63143635),(1035,26397515,39527273),(1748,2316990,32227487),(498,49910920,53512894),(828,27804142,44610183),(355,24637264,36829262),(1808,47180267,52065584),(1382,49540802,25145895),(178,29458217,44544033),(1042,7243145,52240400),(336,34959586,56368194),(806,24865356,32862776),(1501,1984743,31495542),(90,20705060,47203173),(1738,65980611,41259249),(1215,38800729,26414028),(1326,11431942,11314172),(1029,15229508,65906048),(26,51708933,13389317),(1106,61745956,57733070),(1123,15581077,27142507),(1053,23073765,63919005),(1736,38775154,23707828),(941,61052626,18071040),(1351,36775410,40865596),(1961,48949218,383134),(786,52590213,57508883),(1681,64065229,59470505),(1922,49694343,34393289),(1658,8673783,34807911),(1593,37672089,13789883),(873,63734582,3766371),(986,58385394,24477022),(1168,37205235,13410997),(1928,33871218,27742808),(994,54583096,23943770),(849,23224897,106351),(1103,36246139,41841669),(1611,41100990,22222259),(939,40255601,1877370),(1648,15408533,42639033),(363,36960628,39222506),(371,57781327,6147267),(1636,36978940,53492312),(1744,54790185,62474999),(523,2178296,56488540),(1933,45171885,4728053),(171,58255735,1120090),(928,977104,50609834),(1548,18870790,16747637),(551,7347658,53505073),(1280,12388980,23113828),(595,4665099,11238743),(327,17127264,35391900),(1950,11284017,44067473),(559,43500154,47753992),(604,30514510,47152403),(660,33319126,31794235),(234,1586090,20938297),(792,23041324,28247375),(1631,12619105,17342329),(223,17009289,60385798),(1496,34233304,65547797),(429,64797871,40644393),(885,54830604,65468283),(43,15124595,1198868),(814,9828882,2370691),(1473,64417351,10752692),(913,47285284,33977843),(1389,28633006,36554344),(1705,14804199,65563760),(1999,42330382,53540181),(1424,34668407,30255698),(458,35158028,43520530),(63,26501157,45291946),(1180,53914290,21558442),(1352,42342195,28608468),(121,49489516,20039107),(258,64954892,14235917),(1794,3183657,20561259),(145,57613927,5130215),(636,61550661,63034580),(611,49918400,10617119),(853,37912531,16935466),(268,569101,37629103),(1800,57077879,2544536),(1210,54989951,14602241)]
def ops : ℕ := 0x80080060040028018014007004002c01200c007003401e0100088054024013fff805002c01700c006403401b00e007404001e00f8088042023012009c04a02901300a005c02c01500ac05e03001880cc06402d01b80d006a03601d80e007203c01ffffc07c03d01d0100082042022010c08a047023012409004a026012c0a004d027814c09dfff02881480a805502b01640b005a02e015c0b605f03001740bc06203281840cc06303201a00d806703501ac0d206d03a01c40dc06f03801c80e607bfff81d40ec07703c01e40fa07c03f01fc10a08203d020c100081043022c1100840450230112087046823811e0930480248122094fff826012e09504d026413609604f827013a09e05002881460a505382a41420a405302a015a0ac05502ac15c0af05902c01620b4fff82cc16a0b805b02e416e0ba05e82f01760be05f830c1820c006283181840c706203281960cc0647ffc1920d0066833c1a80ce06983481aa0d106b83581b00da06c83741b80db07103781be0e107183801ca0e707403981d40e407683ac1d20ee07603c81de0f1fff83cc1e00f407a83d81ee0f908003ec1f00fa07e03fc1fc10308083f4204105083041c208108fff843021410b084843821a10f08b8444226110089045422811608c046c23211c08d048024211f08e8478244123092049824a12909404a826612b093fffc25812d09784c026212e09904d426e13409c04f827413909f84ec26c13c09e85002821420a20514287fff0a3052028e14a0a9053029a1490a7053c2a01540a5854c2a21550ac85582ae1580ad056c2ba15e0ae059c2be1600b185842c41640b305a82ca1690b405ac2d9fff0b885b82e816f0b985c02da1760b905d42ee17a0bc05e42f617c0bf85f430017e0c0860bffe1830c2061430e1880c4861831618a0c6063c32218d0c706583241930ca86503201980cb866c33819a0cc867833e1a20d0868033a1a40d3868c34c1a5fff86a03521aa0d606ac35c1ad0d786c43601b30d906d036a1b60dc06dc3721ba0de06ec37c1bd0df87003841c10e1fffc38c1c50e2072038e1cb0e887243941cc0ea073839a1cf0e807483a61d60ed87603aa1d90ee075c3b41dd0f007783c21df0f107903c61e6fff87943ce1e80f487ac3d41ec0f887b43de1f00f707d03e41f50fb07e03ee1fa0fe07e43e61fdfff87ec3fe200100880c40c20910207f840420a104083041a20b107084042420f109884442821510d086043221610b886c44422510e889844622411388a3ffe22a11488ac45822e11688c045e23611888c846623411b8a9046a23c11c0a985522a71540aac555fff1528ab455c2ac1590ac05622af1598ad85682bc15c0ae456a2b715d0af45862bb15f8b045802be1610b145882ca1630b1c5902cb1660b345a023e1677ffc59e2d51648b445a42d41698b585b02d716c8b6c5b42dc16e8b785be2e01708b885c62e51738bafffe2e41730ba05d22f21768ba85e02ee1778bcc5d82f417a8be05ec2f117b8bf45f230017d0bfc5fc2fc17d8c046043041828c0c60e3061840c2447e30bfff8c3062e30a1868c386223121878c4c62031518a0c6463831818b0c6c63c31a18e8c8463e3231917ffc6403241928c986543281948cac65c32d1938cb066232f1990cd46683301998ce866c33719c0ce467833b19f8cf86823431a10cf46883471a288e7ffe3401a48d206963461a50d3069c3521a80d3c69a3531aa0d446b03571ad0d546ac3591ad8d806ba3661ae7ffc6be35e1b18d946c83691b08d9c6d43681b10dac6da36c1b70dc06de3711b90dec6f23731ba0df86ea37c1bb0ddc6fa3781c00dfc6f4381120fffc7163831c20e1c70438a1c40e1470c3901c78e3871238d1cb0e4472438c1c98e5472e3981ca0e74733fff1cd0e6c74439c1d00e7873e3a11d18e9c7483a51d48eb87503a61d60eac7543b11d68ebc7663b01d90ed076a3b71db0ee07723ba1de0eec77a23d1df7ffc7803c11e18efc78c3c21e58f147883c91e38f287903cc1e70f3479e3d01ea0f447a43d51eb0f5fffe3d81e98f647b43dc1ee8f787b63e01f28f7c7c23e31f30f907d23e71f10fa07d63ea1f60fb47de3f31f90fb87ea3f11f80fd07ec3f71fc0fe8481fff1fc8ff07fa3fb1ff0ffc8004022019010802406204101480e409205103081640e208903c820415206fffc826414209105882e41820d906883e41c20f1094840419211108483a428212108c852427216109885643021710a886243221690d085e435219890fffe43721b10e087243b21e90e887c43c22010fc886441222110888c445223912489444c225913489c448228914fffe45022791508ae45522911588b045b22c91688b845e23011748c246223391948cc463232117c8d046923611ac8d446e23691bc8e8475123fffc8ec47323c11c08ee47923891f48e447a23d91f090247e23f9200906486242121c904485244122491448bfff923891a48c247924092249224a125892649724a926893049924d927093a49f24f12849444a0252928c94c4a825512b495c4a425392c0968244fff92cc96c4ac25a92bc9624b725c12c89724bb25d12f097c4bd26092fc98e4c626413309944c92659337ffe4ce268133c9a44d426c134c9a24d626a93689c24d726d93649b84e426e9380a9054a2a49530a9654d2a7153caa05522a99550aa25572ab13884845552ac7ffcab45592ad9570ac055d2af1584ac65622af959cacc5652b41590ad856e2b495b4ae056f2b57ffcad65712b915d0ae65752bb95d8af25782bd15ecafc5802c095f0afa57f2c41610b045832c2961cb0c5892c5162cb185902c71644b1a5932728934b2e5942c9163fffe5952cc1658b3259a2cd9678b3a59f2d19680b4a5a12ce1698b485a72d41688b525ab2d516b3ffe5ad2d896bcb5c5b52d916ccb685b72dc16c0b7a5b92dd96e8b805b62df16fcb785c32e09714b8c5c22e21720b925c72e61728b964e8123173cb9a5d02e7174bffe5d32ea9760bb25d42eb9744bac5da2ee176cbba5e12ef1780bc45e42f3977cbc65ed2f37ffcbca5eb2f717a0be45f12f617a4be05ea2fa17bcbe65f52fb17dcbf45f82fc97ecbf86022ff17fcc0a6013001810c065fd303181c9c6245fff9820c1260a306182cc1a60e3079844c2061330a9848c2c61730a1860c3261a30e1874c3e61e311988bffe62030d9884c4a6243149898c5062d31398a8c5863131598b8c5e63031a18c8c6a63331c18d8c6e63931d98e8c8063f31e1908c8864831e939c491fff27518f8c86641322991cc9264a3231934c9864b32b1938c9e6503289948cb065532b994ccb265432dfffccb465c2731978cc065d331198ccc865f3331984cca66a334199ccd866d33799b8cd267033599c4ce667433b19dcce467533d19e4cf867d2758927ffe67b33f99e0d0667e3401a08d026843461a14d0c6883439a24d1468b3499a34d1c68f3489a54d20692fff9a58d2869834b9a68d3869b34c9a80d3e69d34f1a84d486a33511a94d4c6a83549a9cd546ab3561abcd606ad3589ab8d666b435a9ac8d6c4fc12c7ffcd706b735d9ae4d746bc35e9af8d7e6c23619b00d826c53641b18d886c73649b2cd986ca3669b3cda06cefff9b48da86d13699b60dae6d936a9b6cdac6da36e1b74dc26de36f9b80dc46e73721b8cdca6e83731bb8dd26ec3769ba8de26ef3791bcc9da24c375fffcde06f437d1bd4dec6f937e9becdee6ff3801be0e046fe3819c10df87073809c18e0a7083861c24e1a70ffff9c28e1c7123859c40e2271338a1c54e2c71b38b9c68e3a71838c9c70e3e71e3911c80e427233921c98e4e7283949c94e5472b39913a449672cfff9cb4e5c7303989cbce6673439a9cd8e6e73839d1cf8e7273c39d9cf4e8074439f9d04e847433a29d1fffe74a3a31d24ea07523a71d44e907533a59d50eaa7573ac1d64eac75a3ad9d84ebc7623b19d70ec075d3b29daced876a3b69dbcedc7702760940ee3fff3ba9dccee87773be9de4ef077a3b91dd8ef677c3bf9e00efc7893c21e18fdc7853f69e28f0e7ec3f79fc0fe27f53f97ffcfe87f63f99fe4fee7f83fe9fe8ff67fc4009ffcffc8034002011004805403a025014808406201901e80b4072034ec84c010e2043ffe811409206102681440aa05902e81a40ca07103a82140da079044823410207d04c824412a0a504e828fffa0ad05a82c41720c105482f419a0d106283541ba0c906c83a41da0e107a83941f20f108484141fa101088845423211d09084b4271e309e024efffa129086850426213d09284d428a1510a485642aa15d0b285342da1690b885842fa1750bc86243021990c3fff432218d0ca869435a19d0d086a43621c50dc86f43821b50e887243aa1dd0f087343b21ed0fe87d43f21e50f487c440a2011048833c413bc4a5fff442221510e888443222911288c445a23511c88f4482251126892448a26112a89644ba26513489b44e7ffd13a8a344fa2791428a5453228114e8aa45122911528ad45622a115c8b0457a2ad1628b245a22cd16a8b645ba2e11728bc45f230117a78b277092bffe8ba46122fd1768c1461a31118c8c5464231d1948cb468232519c8d4468a3311aa8cd467a34d1a48d746b2363ffe8d946d23751c08dc46f23851b68e246fa38d1c88e547323a11d68e7474a3a91da8f047623b91e48ef47a23cd1e28f547ba3d8f1a4fd12cfffd1f48f847ea3ed1f88f947f240120290247fa40d208905483241d21090b486a42521490c487243d222910fffa449228916489a45523091a48ba46523691e491a47124491d490248523e926492a4a1252924495a49d25a92a497a4c526092c4971e389e225649924d3ffe936499a4d527493b49ba4e527093d4a1a4f128293f4a124f928a9404a2251d2909464a525352929504a7fffd29694c4a725452a49544ab25552a69574aca5612b495b4ae25752bc9644afa5812c69614b3a5892ca9664b425a52d496b3c813d84a696dfffa5b92e296f4b925b12e69744bba5c12f09764bfa5e92ea9804bca5f12f697d4bf26113029864c2a61d307fff4c4262d3149894c1263531c98c4c7a6413249914cba64d3289954cca65933099a4cda67133e99d4cf26813429a34d1269134a792279095fffe9a84d326a534e9ab4d726b13549ad4d8a6c13649b34da26d936a9b84dda6bd3729b74e0a6e93809bd4df26f1387fff4dfa7093889c84e3a71538c9cb4e6272939a9c94e7274139e9d34e8a7493aa9d44eba7593b09da4eca7753bc9dc4eda780f1e4f4128a7853bffff4f2278d3c49e64f427953ce9eb4f4a7a93e09f84f6a7b13ea9f44fba7d93f89fe4ffa7e93f29fbfffa7f5400a02501a815410a065022805426a11507283d420a1450aa84942ca185482875432a9150f285d526a9254a2a5552ca9750d1e509f425afffa7c9530a994f7a7b953aa9c54daa81534a9f54f2a8d542aae5522a89552aa6552aaa1556aac556aac5444a1c558286d554aaffffaad156cab2559aadd56aab955daae9570abc55eaaf957eac0563ab09586ac55632b11590acc5652b2559c9f13a612a440aacb566ab455a0ad3fffab495a8acf56b2b555aead856fab695b2ade56e2b755c8ae25702b8d5caae6570fffd5d2ae8573aba95daaee577abad5e0aec578abc95e6af957a2bd95f0af757d2bf1600b0157eabf95feb0257dac1160ab03584ac1d45079127f896d4427935837ffd446b085852c3161ab11585ac39620b135892c61628b1558cac69636b1758e2c8d63cb16fffa87cf2aa2958eac81644b2458fac95642b265942c9d656b2c5952cb565cb30597acc9666b3459bace5662b3b59b2ce166ab3c59d28a8f3250212f7fffffeb4659eacfd680b3e5a0ad0968ab445a4ad21698b475a52d2d69ab4e5a7ad416a4b515a9ad516aab565abad63ffffff5ad2d656b6b5c5af2d7d6c2b605b22d896ccb675b1ad956d0b695b62da96dab6f5b72dc96d6b705b8ade16e6b745129e049be23bfff9e596f4b755bb2e016f6b7d5bcadf9702b825c1ae1170ab7c5c32dfd714b885c3ae2571ab8c5c72e2fffeb8f5c82e4cf06b925caae61728b975cb2e65734b9b5cf2e71742b9d5cfae89740ba45d1ae95750ba75d32ea575abae5d52eb175ea2b3cd93ec4bbfff5d82ec5440bb35d92ed976ebb45dc2ed5772bba5ddaef5778bc05e12ef9786bbf5e22f19792bc15e5fffd464bca5e3af2179cbd25e62f3d79abd05e9af457acbd45eaaf5d7b0bda5ee2f657b6be35eeaf797cebe05f0af957c8be25f42f9945c79e27f097145abea5f5fffd7d2bec5f6afc57debf05f92fb97e6bf55fa2fd97eebfa5fc2fed7fcbfd5ffb0057f8c02fffa8c180ac036033025814c006023035816c076093021818c0e607b055820c1160b305d828c1960e3069836c1860f307d83ac2161128b0f345001307ffd84ac20517b08d84ec26614b091850c2a615b0b185cc30617b0d1866c3161ab0e1864c3761b30e5875fff51a30f5878c3e62230fd876c41622b101884c43624312588cc4a627312d8a4c4d627b1318a0c5162b31518a6c5762c31658aac5b5189e7ca0625ffffb169466c5c62eb1918bcc5f633b1818ccc68632b1a98d6c6963631b58dcc6f63831c98e2c7463bb1cd8f0c7cfffa8d58f4c7663cb1f58fcc7f640b201908c82641b21990ec85644b221918c8d645322d91ec8e649b241934c9164c326593aa373d194044c6c9c3d0b2799367a4fffb28593eca069a3289946d3569d34dda6cd386a034f5a7cd3b69cb509a7ed436a0fffcf40d3c3cc3511a8ed486a2b525a96d4a6a7b541a8cd516a7354daacd526aa3555aaed596ac3569abcd5f6adb571abad626b1b2994727a52820989ac1fff6b0b591ad0d656b4b5c1ad6d6c6b7b5a9adcd6d6b8b5d5ae8d726b9b5d9af0d7a6bbb5e5af6d7efffb5f1afad836bfb609b08d856c3361db14d886c4b635b18d8e6c8b651b1ed8b6c8364db2ed926cab659b32da06ce3661b3ad9e6592908f445081327ffd968cb56cfb68db42da26d23695b4cda76d436a5b56daa6d7b6c1b62db36d6b6d9b58db26dbb6e1b73fff65cb6edb74dbe6dfb249b5cdbd6de3701b86dc46e2b705b84dcb6e3371db92dc86e63729ba0dd46ebb735ba2dd26e9b755baccb351b1e9ca0a2616ed3761bb8ddd6ecb779bb6ddf6f07ffdbc4de36f2b79dbc2de46f53799bdedeb6f637b9be0ded6f937cdbe3fff6fc37d1becdf56fbb7e5bfcdfa6fdb7f1bfedfd7003805c0ae04703b819c10e0b7083825c14e0d706383dc22e13707385196ca3e3d314184cacb8fffb849c2ce1870cb855c34e1770fb885c36e1e712b889c40e2371238a1c54e26713b8adc52e2c71a7ffdc62e2f71832ddc5ae3371738d5c64e3a71c38e5c7ae3b71f3901c82e3f721b8f1c88e42722b91dc90e49725b919c98e4a72732e948e7a82838999471fff729b951478e4d72ab93dca4e5672cb969caee5872db979cbee5c72eb981cc4e61731b991ccae66fffa915486e6773439b9cd2e6c737b9c9ce2e6d73839d1ce6e7773cb9d9cf6e7a73c39d5cfce7d73e3a09cfee80741ba1dd02e8665da920f525091383a21d13fff745ba31d1ce8d7453a45d1ee907493a59d26e9474aba65d46e9774d3a61d3ae9b74e3a85d49fff753ba81d50ea2752baa5d4ceae755baa9d58eb1757bac1d64ead759bad1d6eeb575b3ae9d78ebb75ebafdd7cec37603b09d88cbc5251eaca14268760fffdd8aec6765bb1dd90ec97653b35d98ece768bb3dda8ed57683b59db8ed776d3b61db2edb7703b87ffeedf76f3b89dbaee7771bb91dcaee67753ba5dd6eef7783ba1ddcef17793bd1decef577c3bcddf6ef977d3bdddfaf0377e3bfd97ca443d5142c4cef00782bc21dfdfff7853c05e1af0b784bc41e24f0c7873c45e2cf0f789bc5de36f1578f3c51e30f28791fffde44f2478cbc95e4cfdd7edbf61e4efda7ee3f79fb2fe27efbf85fc8fe07f1bf95fccfec7f4bf9dfd0feb7f53fb5fdefee794b2fd4967ad28609a9fe4f2efffbfe1fe0ff57fa3fcde54ff67febfe5feeffa7ff4001ff70017fe400e008fff801402600f005fffbcb1ead006804403601900a807404602700f808404a02901780ac06603101680dc07604701a80e408204901e810c07e04cf2b6612930f6050e13a7ffe04f02265ec0a205302a816c0b205702e818c0c206702f81940da07303481ac0de07503881ec10a078ca581f7ffe08304382040ee08f044824412a08b049825c13208d04e826c13e0a905082ac1460a505382ec15e0ad05b82c4169e5ecc05231eb0a1a269fffc17e0b90603d7c189e62f1a82f41860c7065832419a0cf06883541a60d706e83641b60df07283a41c3ffe7ae838bd5e0eaf1c83b41de0f107a83cc1f20f707d83f42020ff0828424206107085843422211308a845c23210f08f8473cd5986a4f3d8943c4d7fff7ad3d62121091849425612909384bc26e13109684f427613509c84cc27e1410a2851c29a1490a1852fffe1510aa7acc2a6156f3285642b615d0b1857c2c21650b385ac2de1690b685e42ea1730bf85dc2e217d0bd861430e1810c57adb3054927b328a89c7ffea4d7ae4319ebb0c4863c3221950c9866c33e1970cc86743461a10d3869435e1ab0d886a435a1b30dcfffa939ec70dd86d3d821bd0df871c3821c30e2873c3921cb0e8875439a1d30eb87643b61dd0f287843ce1df0f187b43e21f2f5e6632944f6451413933321fb0f487d3d8a1f90f7fffc4161f70fe88243fe201101881441a207108884c42a20f10b887443221bfff667c441ec9112889c44623111988a445623511688bc47a23711c88fc476243122890448e251124893449624f12c895c4b5ebecc45299ee4a2c276fffbdc625512e897bdc226513689844c626713789a44d627113989e44ea27713d8a044fe28313e8a2450bfff1457ba4519ec31478a4452629514b8a6453629d1528a8454e29f1548abc5462ad1558ad45622b91598adc57e2c51608af3dc999aa553dd945c4e7168fffc58e2c24f58b345922cb16a8b4c5ae2db1678b745be2d91708b9c5ca2e31788bcc5d22f71758bd7ffe2f917f27bc6022fd1838bb46063051848c2c61a30f17d8c7462231318a8c9c63e31918b8c846363291928cac65a4f91977b433394ac7ba28c09d4a35fff669c66633719a8ce467633d1988cfc6823451a38d2c6923431b18d346a635f1ae8d3c6b63671b2fff946636f1ac66446e23611b58dd46e63692808db46fa4fd27d93fca22503282941ca1e51328a9424a1650d28c9474a3e376f736682940f7c51d13cfffd9a4a528de334651b1bf8e0ca465272909494a2e52d29894cca5e53929a94eca7a5412a394dca7e5431bdfffb3594752a5656470238f2a29534a9254f2aa954caa25572ac956cac25632b39594ad256b2bc95b4ade5732b895d4709eeacd552f1ee0a382787bbfffdef31c68e1cafe57b1c895dcafa5832c59604b0a5892c6963cb2e5992c39654b3659d2d19694b3ded31cafffc7365a12d3796c7125ab2d496b4b625b52d796ecb725b32db96f4b7e5c12e4970cb9a5cb2e9976cb9e5d52f08e5bdd99a8a543db14484ddfff8e61ef63931cf9764bba5d12f1977cbd65d72f297b4bce5e92f797c4be65fd2fb97fcbea601301982fffe39d1d08ea4c0a60674d9834c1e609308985cc3261330a986cc3e61d3109894c4662731498c4c5663531998dcc766431e27b2b3994b87c02970a299aeca4fffb2a1954cd966d331d8eacd8662b3719b6ce866eb3a99cece9676b3b19e0cf167733ad9ded02fffb3cd9e4ce1664b2a5928c7b630b11d85ac135fcaf7d78abab5c8addd6bab43594ac3d5eaadb560aa9e64131c98f4c7e3c8f8a67b297cfa4531146fffd4aecf89914782647324993cca264b3299934cb665932a9974cae66732f99bccca66933699acce667133a5307ffd9bd33d99fc7466773409a24d0668533c99f4d0e68f3459a34d3a69134f9a4cd4a6993519a6cd566a13539ab4785ef0cf552c1ed0a2026c67cc79bfff3578f44d526b135b9accd766b535c9afcd7a6c33609b14d8e6cd3689b4cd9e6d536c9b74db63c6cf4fffc7966e736b9b7cdc26e93719b94dd66ed3789bccdde6f737a9c04df270338a9bece0a7093859c34e227073878fdbe319f4a593da94444daa61fffce24f7938d9c7ce5271738c9c74e4a7213939cbce6a72b3a09c8ce5a73739f9cf4e8673b3a4be27ffcf8339c9d1297674d3a39d2ceaa7513a99d5ce9e7593ad9d74ebe7713b09db5f227697c59d8df7af937c6befced67751e97c5b3dd4c47c228f09ebffed058f3c7ae76f3bd9dccef27773c19e04efa77f3c29e24f0e78b3c79e34f2a7913ce9e5cf467937cafffcf4a7ab1fd665cf423a53cf9ea4f5a7bb3d39ebcf627b73d99ef4f7e7b53e19ee5f32fad3e5bf05f3af8f7f89f04f8a3fef7b67da990fa652f145fffe3ab1d68ed474e3d91d98ec475e4011fa90347f23d52019014812411207901c7fa40b20990b4852417215fffc82a43520c8f6c76e38b1a88c8c5de2bb143894c43e1eb0db860c29e11b07382cc0fe04b00b7f8df36fc33e39f248b9f1acfd5329f14a4227d631fffd94f1ab655c6aa7d13e99f54fca7d73ec9f7cfc27db3ee9f8cfce7e93f8bf1df92fc57e5c09dfe5a03217917b3827ebfffa02cfd98c53fa9fbcfe67f73fc9ff500af97403a03d012ffb40abfe5feefd17cfbf3e0b68114068f73c7595aa093b3130843ccfcfffbe4281940ba04d03efcd40da08503a823418a095fa6fe17fabff6003003812c0ae0bafff814c17d05bffecfea09d071f1d41da12507a853425bf5df4700541fc01e05b02f819c0c60b306181bc02dfb2fa581ac1950828452187c8b4114cc7c328f89efffef8f7ca508e433426a10d0aa851436a15d09ea41439a1bd486875523a915492a4d527a92d4a2a5752afffbde9f3321ba16d0c282f43ba20d0f2a5352ca9d54b6a7752ea9f54fea6153caa15502a7b541aa1d4c7067846aa5d0e243af92684299cfb05341487ffd9c721ca1ed0faa8b556aa35512a91547aa55552aaf55baacd56b03b555c1ae0c708f848c24e12b0f54436805573fff440aaf4776ab155faaed58aac3560ab75596adf87cc4a5592ae1851c1a607b0097eabe8601b0fb571a1fc879eface55209e749f2255fffc8827fb419a21511282b414a22d0b288d449a25d11e895451a2451428a5453a2a51328ab457a2c515a443fffa2dd1728b345da2fd16a89b42fa0dcffe7cf3cd9d9ce666ff3659a5ccc662f2fd971cb2655f295c126202ae545e918be95a12a6a3e314884fca76fffd1ba8c921fa3651ae8db573aba55daaeb579abc60deaf557bc2755df0cd84bc32618f0c5861c307ffe460a5aa3055f290b462a37d622aff58aa38562eafd58cac4e1ef12d881ad2e13706d81cc045fbafa981fc32d6468c32347d234294ee7d929a8a47ffed1a7b3483a862f02907d63ab1f46aac6d642b25596accd64eb2b594c11602b09f852c2661434d3869fffb419e092227b647c28e35a2a39d662b4f5a3ad4569ab497d3ad556a70737edc2ae0eb043807c33e1af077868ad651d2466f93685a9e0fa85301467ffda07236a3ad1ca90d477a4256aeb5b489ad856bab655afad9d6f2b7d5c0ae156feb875c1ae256f6b8ad1bfffc8d685d479a43d1e2915488ae3571eb955c8ae65726bb15cdaee575ab975b1acbd5f6ac7549a97e14f15d5d7a5048f1f4cd075319efca36277fffd239e6948baedd766bb583eaeee0f30e1854c3660e30db86ac37e1bb0fd87fc4be2571378b0c57e2c693ffffa4f577abc6f37aefdfc6faf5e0c05e08307f856c39620b165898c4461cf0b1840c12e032fe57d8c41e2cebc34a59193ea1a1ca693e3948c4fffff7d4bcc2451238a1948de8675e5af2579abcf5f0af157cabe35f3afa57d6bed5f8afbd7e6bf560bb067ffde66f96912c83647560aa53528ac2160eb06d83ec23613b14d856bf75eaae856dab39582ab4553aa69899c5ad84a86b2497cab4714f27d52990a3a427fff9085232c2f616a50d7f2949624b146166c4b62ac425f5710b88ac43623313589cc51628313f8b691ed18e947614fffd2363b95fdb0c589ac4f62cb15d8cac5f62ec5a596311d874c2de10704f80dbf9df6713d89db1f529e424f676652898f044de11d7ffe49561ba54d2aac63642b39590ec61641c51e02711f8b9c46e2df1918bbc5c63371998cbc6563274d54a8fffd902bff4abb1fc77ac8b65db2cd91acb9674b2d638efdf8bcc50e21f0e3857c1ee08f1538bad366a0f19f675a5cc931f58d125371f28a4c282fffc8ee95b65fc60616b1498a5c44e29b17b8bec7362ff19d8fcc72e3431c98c1c71639f1ff901c7f64c3fff4ac91cd9df1858a7c69e3a32698fdc98e4cb22d900c7563471878aac45e1db0b9842c13603afe97dad4166cacc14bc925be5da3ea7a3eb14cc51ffffaff58654494b0b24597ad4d678b60e2a32078e9c76e40b209905c99e52b29794ed346537509a9dd437ffec0164bb32289ec5b47ab24e3571a58ebb4659cf20d8efc83e45f299935ca7e597367a9ed4e6a234ddab8cccd9da95d2487be34754fa7db29b8a4e8cdfff7d53ec6423604926d2bec03634b19d96ecf367eb1c59ead1d68db47d9f2d27690b3eda52d4f6a879b7ffe4c4f7e91252e2d534bdb255a56d23698b3dd98ac89635b0d580ebd35cfadad66eb03567aa6d4cf545964b5552ea49cfa7688a9acf92525140fffe8ecc95a3e5a4ad2d647b55d1eed856c0c145b0f1898d8c6e63531af8dad5b636f56f8d6d696b475a1fffa5952eec6f6ada48325ad59680b265b1326d6c9ca865ff2d591cd5d655f2fd9b8d0d6afb549a8ad386b63331716a694991ed4d2253e1f68a6c292fffd2fa96b4b47bfd306c9d64db27d302ca3890c9c64df1bb952caa6bcb2ad99eca8ebbb2abaecd75ebaa8fbfffa6a3e0296748fa5fdabed61661b63e4eb231953cb3679b399b39cc0666b39bad5d5dea8350fa6dd77e6d2e554d3927beada1ea6f3e5949c507fff7c0c8fa4cf240a615a1680367fc8de427235923c8f648724191fd936477649b23d916467641b1fd8f7ffdf05250911e4223df4d5b62e3b3245958a49db1b2cf9ced0de73f671981ccdebb75a7ab9d4fea174d7b21cdadb8a9af2657d734854fc7dc29c0a53ffef6b931c8aad2ed1eb4cdabad6547fb6663bb1e9875c7963c71e18dec79eaf35adad4d9d6cef67bb52fffb44df3122db88c7ce9d972db4e598f2bb939cb466db3cf982cc26cf365199cd7a6b6b581aa1d4669cb6aba1eb6d52464d0fad69229ecfae53914ad13ffff492a33d1968fd4b1a61d2569294c7a6253169954d8a77536e9db4d6a6e53c6a154efa84541ea0dfffa79536a98d4b6a4d520a8d144ea1a506a8013e69e64eca73137e9b24d2a66131697e4b8a5912ae94a6d4f43b6c8a8649a9f5ed205401f74a742963ef7ffd47b6db9135206ccd4c9c7b642b27993bc9ee4fb281b0eca0ec3327faf0d84ec2360fb06d82ec13fff251a6ca8ff21675fa79db7724b983cb4dc3b2859b7ce8e7af6afb3fd92e6775e3ad7d5eea8f513a6fd85687ee1f5119333e71a4aa7f3ef94ec52ffffa6ec8fe9bd4e1b4dda7e9c16b7b5b5ad6d356b1b655b2ed9d6b3b66db7adbf6f9b705bdedb96f5b7a7ffe9e1245a66538ae59713a34db86d9f6b8b4f5a06ccb650b1b5872c055e8ae756d2b35580ab35532a65b54cf45bdaa1326b7d9348d5047e229f0a6a4daa81a86fffed05269b425a1ad0790ec8664372258f5c87ed03221b5ad85edcb6e3b56db7ed636dbb6cfffc94a4834f5b7c281eccf710b72e61b2b39a0cb667533dd9badaded0764fb0dd79eb6757faa5d45e9c76dda1cb94543a4d8fb3693aa18fca54114efffea17652a6fe3dedcf6a0b71d38f223926c93e4a3255929d536dd371db73dae6e2f715b76dc46e1f70dfffa7a5396df56d1a4bdc52e53944cb8669337d98ad1067a76f1b5ed9f6cab621af6d6e6b0b551a8ed3a6e373a56e4a8849b9edad265419f80a782988f97ffe92d6d0c9247d2dd5943b4ee5af2b595fcb6ed132dfb42dbaee3f6b3b8cdd2ee27747ba2dd0ee82cd525692153dedcdfffb8964af2e3987cdde6873d5a22dc86dc36bbb43d94ec3f5ebadbd60ea9f51ba73dd26742e574988fabce195ca0c3b4131044150ffffdba31f1945cae65832dd975cb9e5d32e5976cf966273119efd11e6173d9a53d2969474a1a4fd277ffe9f5a24b9867c33ab9bccd1662f2ef961ca3e4b72278f9c6ce317157891c3be177087829c07dfd6fb7ba6d2c5beea2526f7c3b4a15087e129e8a67fff4e7a74dad248795eb5cd39328d95bcbc65e733fb92dc8ef7b7bbbdcdd56f6b7b3bd8debef5b7abbd4a8a494ffff4fbcbd5266d756fecdce9573db9d3cd2ee9f72bb77db0ed1f65bb13d7ceb7f58baabd48e9df7bfa21b8bd3a248ef9a67fa96cf6e513137d2dda1bfff92cc956c3d61db695b4edd96e9b775bf6df96ffba65d2ee95704ba45d1ee8d745ba25d0ee84d29fffc9c2457515b97dc56e016edb6bdaf6d47689b35d956c77621b03d7b6ba75b9acfd616ad7551a9bef6f44d749a7b4951f60d0c5341f10a4027cfffdcba99b731c96539b2f798db75e63b6f79a3cd3eeb3751bc4de1ef0b783bc0ddfeefb77bbbcdddeeeacdffffa755322e31732cc6670334da5cceb6f83451baedca6deb6c1b46d966c4b5f1aded626aab521a76de467d2e9f4fc92c3ed1a20a6c3e414905014ebfffdbc6489271b365c06da9669b345e16e6771abc15e06f0177fbbf5df6ef977bbbd5de6ef1777bbb7ffe9f3246914dd36e6b719b815bbedab6bbb50da1ecdb653b1cd87ec0b5ebae8d6deb3b583ab4d53ea6bba9d2b5e0ea272727ceb4b15107e42a00a73fff1f85055cda9399d7b9be7633539dadd7eff33b3bc6dd5efe3793bf6dfaef177c7bf2df8efc37dfbee542c96ee9d4f8d12fffee399bdcc8e9673e3be1de3eeb7727b79dafed17657b11d7beb77587aa9d47e9d77f39dbb9a526e3eef1f657a82cece4c310fd3f7fff70b6955c8ee11707b8ddc16ea5703b9d5d56e3b79bbcd5d46f31797ba85e56f29793bc95e46f21fffa7fde119c5753b9f5c7ee0d6f0b6b5af2d45688b375952c75620b0357b2ba55b8acf5612ad5550a9b6fd34a9796a8b49d5f08d2d5449fa8a8c2a2fffdd5b351788cc9be7b35b9f3bc3e7db7f7c30e17efcf85bc2ce15f0ab853c28e13f09b84bc24e11f08af0dfff7cfdd5344f73dc6fe6ff32ba5bdff6f8b795bb0dcb6df36c5b48d976c535f5ae0d636ab3525a78e18e7e6f3b50192ebedda2aa713e694a450bfffb8f5c82901994cc95c8732198fe0c6fdf82dc15dfd704f825c11e08703f81dc0de06702f815c09e045466f1779ebabe8b73bdfffcd5f0d74c3c01df26f37767b99dbfed97697b31d8bebf75c7ac9d57ea574f7c1bce2dc969071df79cb25d3e674f255881fffecb07a9bd49ea2f507a7bd39e9af4c7a5bd29e92f487a3bd19e8af447a1bd09e82f4079fbcf9e7af3c6993ed9f44f857b77ffde74f207833bb1da4eb874f3a11cd4e5071b3871c04de86e736d1b34d806b335338299e0b9c52763f2f54658a834ed24c5110e8a6f13a31b9267effffbe7d155ce785dc65e32718f8c5c61e30717f8bdc5de2e716f8b5c59e2c715f8ad722fffde2b3559f8b9e695f389c34e0bf0037cdbccdd96e636fdb64da56cc362dafcd716b2355da94d3d71a3459799a7f4969f6ad145381f30a50284b84dd66f1bfffd17e8bb9a3c1ad15f0cb99bccce65f32b993cc8e63f31b98bcc4e61f30b983cc0e5ff2fbfff70abc65d634619e1e35e71f86fc1de01efa779fbb5dcdee076cfb4dd99ec675ffae5d65eac752fa7de67696af3951a93a3e19a5ca8a3f3150853d51893b7fff35dc9fd2ef1a79399dde336ff7931c97e4b7257929c93e497247921c8fe477237919c8be457ffe4afcd2a8067d73b9c6ace0f0db839c02df46f3b769b9adc06d9b699b32d8c6bfb5c9acad586a5b4f9c99d2f5e7ea3b2797d0b4c551a7e92a28a8699dfffcd6670b8a3c50e27f13b387c4ce25f12b893c48e23f11b88bc44e21f10b883c40e1ff0fb87bc3cd317fff9ab4cfe4d678b8db9afe1cf07f80bbebde8eedf73bb83db4ed3f66bb1bd80eb9f59bab3d4ce9ff8a79c8bd0540a4b8fb868b29c8f9c52a143678d51dc878fb7217909c83e417fff901c7fe3f71f78f9c7be3d71e78f1c77e3b71d78e9c73e3971c78e1fff536f33f3efc9b8f8f19f89bc33e0cefff7cbbcbdd8ee5f6fbb63da4ecbf62bafbd70eb1f55ba93d3cf2074bf7a1a8bc9cdf36d2b5439f8ca7e29bfffde8f3939fcd24e71b48fa46d22e913487a42d20e90347fa3ed1ee8f3477a3ad1ce8e346fa36d1ae8d34cbfffd19dcff3fb9e5ce5e6c732f97dcb1e52725f915c7de38718f8adc49e1e70bf845c15e046fef7dde50e92ef4f50392fbeeda2ea733e794ac50ffff7eb3f55f40fb97e93f45fa0fcf7e73f35f98fcb7e53f25f90fc77e33f15f88fc37e13f05f80fbf7df7ffdf74fa37c4bdbdeaaf3b790bc1dddaed375cba7dd0ae6b728b8ddc3ae036f4b73db6ad9b6c0b59da9bcd3d31de96a372777e9b4bd5167e72a18a7e9a3fffbb9ddcaee3770b9dddbaedb76cbb5ddaaed3768bb3dd9aecb764bb1dd8aec3760bafdd7aebb75ca8f5e92f1dfffbad5d02e4d70cb795b62d7d6a4b4559c2cad63cb115822bdd5d4add5682b0d56caa954e393b9dfbb7d32e44ef8366fa8ecf2e4f3127ffff3f5cbbd2572e793dcb7e5b72d7969cb3e5972c7961cafe5772b7959cabe5572a7951ca7e537297949a60ffff3433ffca3e44f1bf8abc3be10f01f7dbbd3ddcee7f70bb6bda8ecdf63bb03d74eb3f56ba9bd40f2f749b7a2a82c985f7ad1953a9f44a5a289e6bffff9df25ee76f3b39d7ceae74f3a39cfce6e72f3939c7ce2e70f3839bfcdee6ef3739b7cdae6cf3624f5fffe6b72e3945c88e377153875c20e036fb37a5bb8dcf6e136d5b50d9b6c73605ae8d676ad3535a80e786922f515049303ef1a30a743e814b0511a19fffe85f42da15d0a684f425a11d08683f41da0dd06682f415a09d04681f40da05d02680f405a01d00699b499a32fffe7fb3c99cacd8665b2f9962ca464bb2298fac70631b159892c3c617b08982ac085fdafb9cbcd0c5dd29a122c7c4339148079c27c09539e3d0ae84ffffa0fd06e82f413a07d02e80f4039ffcfee7ef3f39f7cfae7cf3e39efcf6e7af3d39e7cf2ffff3bb9a9cbae50721b8d9c52e1c707b809beade86edb739b82db46d3b669b1ad806b9b599ab2d4c69fba11a64bd354724f0fd46982a30fd05441507ffef857c1be05efef7d7bdbde5eeef757b9bdc5edef6d7b5bda5ecef657b1bd85ebef5d7adbd65eaef55fffbd4de3eeeb75bba0dc9ee1b6f3b6cdafed4b68bb38d95ec7b623b04d7bebab5bbad0d61eadb553a9cf42f4cf7c3a8fc9edfaed335479faca8e2a3
open Friedland.Binary.PivotSteps
def mask := geometric 7436 7686
def z0 : State := (groupRows 7436 63 (row 11 26 26 P) 122 0,ops,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1 : State := eval% ((advance 7436 mask 12 z0).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 : advance 7436 mask 12 z0 = some z1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2 : State := eval% ((advance 7436 mask 12 z1).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 : advance 7436 mask 12 z1 = some z2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3 : State := eval% ((advance 7436 mask 12 z2).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 : advance 7436 mask 12 z2 = some z3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 : State := eval% ((advance 7436 mask 12 z3).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 : advance 7436 mask 12 z3 = some z4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 : State := eval% ((advance 7436 mask 12 z4).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step4 : advance 7436 mask 12 z4 = some z5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6 : State := eval% ((advance 7436 mask 12 z5).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 : advance 7436 mask 12 z5 = some z6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z7 : State := eval% ((advance 7436 mask 12 z6).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step6 : advance 7436 mask 12 z6 = some z7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z8 : State := eval% ((advance 7436 mask 12 z7).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step7 : advance 7436 mask 12 z7 = some z8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z9 : State := eval% ((advance 7436 mask 12 z8).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step8 : advance 7436 mask 12 z8 = some z9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 : State := eval% ((advance 7436 mask 12 z9).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step9 : advance 7436 mask 12 z9 = some z10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z11 : State := eval% ((advance 7436 mask 12 z10).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step10 : advance 7436 mask 12 z10 = some z11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z12 : State := eval% ((advance 7436 mask 12 z11).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step11 : advance 7436 mask 12 z11 = some z12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 : State := eval% ((advance 7436 mask 12 z12).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step12 : advance 7436 mask 12 z12 = some z13 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z14 : State := eval% ((advance 7436 mask 12 z13).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step13 : advance 7436 mask 12 z13 = some z14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 : State := eval% ((advance 7436 mask 12 z14).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step14 : advance 7436 mask 12 z14 = some z15 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 : State := eval% ((advance 7436 mask 12 z15).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step15 : advance 7436 mask 12 z15 = some z16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z17 : State := eval% ((advance 7436 mask 12 z16).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step16 : advance 7436 mask 12 z16 = some z17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z18 : State := eval% ((advance 7436 mask 12 z17).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step17 : advance 7436 mask 12 z17 = some z18 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z19 : State := eval% ((advance 7436 mask 12 z18).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step18 : advance 7436 mask 12 z18 = some z19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z20 : State := eval% ((advance 7436 mask 12 z19).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step19 : advance 7436 mask 12 z19 = some z20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z21 : State := eval% ((advance 7436 mask 12 z20).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step20 : advance 7436 mask 12 z20 = some z21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z22 : State := eval% ((advance 7436 mask 13 z21).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step21 : advance 7436 mask 13 z21 = some z22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 : State := eval% ((advance 7436 mask 13 z22).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step22 : advance 7436 mask 13 z22 = some z23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z24 : State := eval% ((advance 7436 mask 13 z23).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step23 : advance 7436 mask 13 z23 = some z24 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 : State := eval% ((advance 7436 mask 13 z24).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step24 : advance 7436 mask 13 z24 = some z25 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z26 : State := eval% ((advance 7436 mask 13 z25).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step25 : advance 7436 mask 13 z25 = some z26 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z27 : State := eval% ((advance 7436 mask 13 z26).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step26 : advance 7436 mask 13 z26 = some z27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z28 : State := eval% ((advance 7436 mask 13 z27).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step27 : advance 7436 mask 13 z27 = some z28 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z29 : State := eval% ((advance 7436 mask 13 z28).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step28 : advance 7436 mask 13 z28 = some z29 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z30 : State := eval% ((advance 7436 mask 13 z29).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step29 : advance 7436 mask 13 z29 = some z30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z31 : State := eval% ((advance 7436 mask 13 z30).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step30 : advance 7436 mask 13 z30 = some z31 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z32 : State := eval% ((advance 7436 mask 13 z31).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step31 : advance 7436 mask 13 z31 = some z32 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z33 : State := eval% ((advance 7436 mask 13 z32).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step32 : advance 7436 mask 13 z32 = some z33 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z34 : State := eval% ((advance 7436 mask 13 z33).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step33 : advance 7436 mask 13 z33 = some z34 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 : State := eval% ((advance 7436 mask 13 z34).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step34 : advance 7436 mask 13 z34 = some z35 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z36 : State := eval% ((advance 7436 mask 13 z35).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step35 : advance 7436 mask 13 z35 = some z36 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z37 : State := eval% ((advance 7436 mask 13 z36).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step36 : advance 7436 mask 13 z36 = some z37 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 : State := eval% ((advance 7436 mask 13 z37).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step37 : advance 7436 mask 13 z37 = some z38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 : State := eval% ((advance 7436 mask 13 z38).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step38 : advance 7436 mask 13 z38 = some z39 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z40 : State := eval% ((advance 7436 mask 13 z39).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step39 : advance 7436 mask 13 z39 = some z40 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z41 : State := eval% ((advance 7436 mask 13 z40).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step40 : advance 7436 mask 13 z40 = some z41 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z42 : State := eval% ((advance 7436 mask 13 z41).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step41 : advance 7436 mask 13 z41 = some z42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z43 : State := eval% ((advance 7436 mask 13 z42).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step42 : advance 7436 mask 13 z42 = some z43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z44 : State := eval% ((advance 7436 mask 13 z43).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step43 : advance 7436 mask 13 z43 = some z44 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z45 : State := eval% ((advance 7436 mask 13 z44).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step44 : advance 7436 mask 13 z44 = some z45 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z46 : State := eval% ((advance 7436 mask 13 z45).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step45 : advance 7436 mask 13 z45 = some z46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z47 : State := eval% ((advance 7436 mask 13 z46).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step46 : advance 7436 mask 13 z46 = some z47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z48 : State := eval% ((advance 7436 mask 13 z47).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step47 : advance 7436 mask 13 z47 = some z48 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z49 : State := eval% ((advance 7436 mask 13 z48).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step48 : advance 7436 mask 13 z48 = some z49 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 : State := eval% ((advance 7436 mask 13 z49).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step49 : advance 7436 mask 13 z49 = some z50 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z51 : State := eval% ((advance 7436 mask 13 z50).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step50 : advance 7436 mask 13 z50 = some z51 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z52 : State := eval% ((advance 7436 mask 13 z51).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step51 : advance 7436 mask 13 z51 = some z52 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 : State := eval% ((advance 7436 mask 13 z52).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step52 : advance 7436 mask 13 z52 = some z53 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z54 : State := eval% ((advance 7436 mask 13 z53).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step53 : advance 7436 mask 13 z53 = some z54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z55 : State := eval% ((advance 7436 mask 13 z54).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step54 : advance 7436 mask 13 z54 = some z55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z56 : State := eval% ((advance 7436 mask 13 z55).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step55 : advance 7436 mask 13 z55 = some z56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z57 : State := eval% ((advance 7436 mask 13 z56).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step56 : advance 7436 mask 13 z56 = some z57 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z58 : State := eval% ((advance 7436 mask 13 z57).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step57 : advance 7436 mask 13 z57 = some z58 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 : State := eval% ((advance 7436 mask 13 z58).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step58 : advance 7436 mask 13 z58 = some z59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 : State := eval% ((advance 7436 mask 13 z59).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step59 : advance 7436 mask 13 z59 = some z60 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 : State := eval% ((advance 7436 mask 13 z60).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step60 : advance 7436 mask 13 z60 = some z61 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z62 : State := eval% ((advance 7436 mask 13 z61).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step61 : advance 7436 mask 13 z61 = some z62 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z63 : State := eval% ((advance 7436 mask 14 z62).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step62 : advance 7436 mask 14 z62 = some z63 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z64 : State := eval% ((advance 7436 mask 14 z63).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step63 : advance 7436 mask 14 z63 = some z64 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z65 : State := eval% ((advance 7436 mask 14 z64).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step64 : advance 7436 mask 14 z64 = some z65 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z66 : State := eval% ((advance 7436 mask 14 z65).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step65 : advance 7436 mask 14 z65 = some z66 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z67 : State := eval% ((advance 7436 mask 14 z66).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step66 : advance 7436 mask 14 z66 = some z67 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z68 : State := eval% ((advance 7436 mask 14 z67).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step67 : advance 7436 mask 14 z67 = some z68 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z69 : State := eval% ((advance 7436 mask 14 z68).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step68 : advance 7436 mask 14 z68 = some z69 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z70 : State := eval% ((advance 7436 mask 14 z69).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step69 : advance 7436 mask 14 z69 = some z70 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z71 : State := eval% ((advance 7436 mask 14 z70).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step70 : advance 7436 mask 14 z70 = some z71 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z72 : State := eval% ((advance 7436 mask 14 z71).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step71 : advance 7436 mask 14 z71 = some z72 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z73 : State := eval% ((advance 7436 mask 14 z72).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step72 : advance 7436 mask 14 z72 = some z73 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z74 : State := eval% ((advance 7436 mask 14 z73).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step73 : advance 7436 mask 14 z73 = some z74 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z75 : State := eval% ((advance 7436 mask 14 z74).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step74 : advance 7436 mask 14 z74 = some z75 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z76 : State := eval% ((advance 7436 mask 14 z75).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step75 : advance 7436 mask 14 z75 = some z76 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z77 : State := eval% ((advance 7436 mask 14 z76).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step76 : advance 7436 mask 14 z76 = some z77 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z78 : State := eval% ((advance 7436 mask 14 z77).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step77 : advance 7436 mask 14 z77 = some z78 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z79 : State := eval% ((advance 7436 mask 14 z78).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step78 : advance 7436 mask 14 z78 = some z79 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 : State := eval% ((advance 7436 mask 14 z79).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step79 : advance 7436 mask 14 z79 = some z80 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 : State := eval% ((advance 7436 mask 14 z80).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step80 : advance 7436 mask 14 z80 = some z81 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z82 : State := eval% ((advance 7436 mask 14 z81).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step81 : advance 7436 mask 14 z81 = some z82 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 : State := eval% ((advance 7436 mask 14 z82).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step82 : advance 7436 mask 14 z82 = some z83 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z84 : State := eval% ((advance 7436 mask 14 z83).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step83 : advance 7436 mask 14 z83 = some z84 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z85 : State := eval% ((advance 7436 mask 14 z84).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step84 : advance 7436 mask 14 z84 = some z85 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z86 : State := eval% ((advance 7436 mask 14 z85).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step85 : advance 7436 mask 14 z85 = some z86 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z87 : State := eval% ((advance 7436 mask 14 z86).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step86 : advance 7436 mask 14 z86 = some z87 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z88 : State := eval% ((advance 7436 mask 14 z87).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step87 : advance 7436 mask 14 z87 = some z88 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z89 : State := eval% ((advance 7436 mask 14 z88).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step88 : advance 7436 mask 14 z88 = some z89 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 : State := eval% ((advance 7436 mask 14 z89).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step89 : advance 7436 mask 14 z89 = some z90 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z91 : State := eval% ((advance 7436 mask 14 z90).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step90 : advance 7436 mask 14 z90 = some z91 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z92 : State := eval% ((advance 7436 mask 14 z91).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step91 : advance 7436 mask 14 z91 = some z92 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z93 : State := eval% ((advance 7436 mask 14 z92).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step92 : advance 7436 mask 14 z92 = some z93 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z94 : State := eval% ((advance 7436 mask 14 z93).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step93 : advance 7436 mask 14 z93 = some z94 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z95 : State := eval% ((advance 7436 mask 14 z94).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step94 : advance 7436 mask 14 z94 = some z95 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 : State := eval% ((advance 7436 mask 15 z95).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step95 : advance 7436 mask 15 z95 = some z96 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z97 : State := eval% ((advance 7436 mask 15 z96).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step96 : advance 7436 mask 15 z96 = some z97 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z98 : State := eval% ((advance 7436 mask 15 z97).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step97 : advance 7436 mask 15 z97 = some z98 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 : State := eval% ((advance 7436 mask 15 z98).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step98 : advance 7436 mask 15 z98 = some z99 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 : State := eval% ((advance 7436 mask 15 z99).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step99 : advance 7436 mask 15 z99 = some z100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 : State := eval% ((advance 7436 mask 15 z100).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step100 : advance 7436 mask 15 z100 = some z101 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z102 : State := eval% ((advance 7436 mask 15 z101).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step101 : advance 7436 mask 15 z101 = some z102 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z103 : State := eval% ((advance 7436 mask 15 z102).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step102 : advance 7436 mask 15 z102 = some z103 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 : State := eval% ((advance 7436 mask 15 z103).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step103 : advance 7436 mask 15 z103 = some z104 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z105 : State := eval% ((advance 7436 mask 15 z104).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step104 : advance 7436 mask 15 z104 = some z105 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z106 : State := eval% ((advance 7436 mask 15 z105).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step105 : advance 7436 mask 15 z105 = some z106 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 : State := eval% ((advance 7436 mask 15 z106).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step106 : advance 7436 mask 15 z106 = some z107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z108 : State := eval% ((advance 7436 mask 15 z107).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step107 : advance 7436 mask 15 z107 = some z108 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z109 : State := eval% ((advance 7436 mask 15 z108).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step108 : advance 7436 mask 15 z108 = some z109 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z110 : State := eval% ((advance 7436 mask 15 z109).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step109 : advance 7436 mask 15 z109 = some z110 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z111 : State := eval% ((advance 7436 mask 15 z110).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step110 : advance 7436 mask 15 z110 = some z111 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 : State := eval% ((advance 7436 mask 15 z111).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step111 : advance 7436 mask 15 z111 = some z112 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z113 : State := eval% ((advance 7436 mask 15 z112).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step112 : advance 7436 mask 15 z112 = some z113 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z114 : State := eval% ((advance 7436 mask 15 z113).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step113 : advance 7436 mask 15 z113 = some z114 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z115 : State := eval% ((advance 7436 mask 15 z114).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step114 : advance 7436 mask 15 z114 = some z115 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z116 : State := eval% ((advance 7436 mask 15 z115).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step115 : advance 7436 mask 15 z115 = some z116 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z117 : State := eval% ((advance 7436 mask 15 z116).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step116 : advance 7436 mask 15 z116 = some z117 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z118 : State := eval% ((advance 7436 mask 15 z117).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step117 : advance 7436 mask 15 z117 = some z118 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 : State := eval% ((advance 7436 mask 15 z118).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step118 : advance 7436 mask 15 z118 = some z119 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z120 : State := eval% ((advance 7436 mask 15 z119).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step119 : advance 7436 mask 15 z119 = some z120 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 : State := eval% ((advance 7436 mask 15 z120).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step120 : advance 7436 mask 15 z120 = some z121 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z122 : State := eval% ((advance 7436 mask 15 z121).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step121 : advance 7436 mask 15 z121 = some z122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z123 : State := eval% ((advance 7436 mask 16 z122).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step122 : advance 7436 mask 16 z122 = some z123 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z124 : State := eval% ((advance 7436 mask 16 z123).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step123 : advance 7436 mask 16 z123 = some z124 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 : State := eval% ((advance 7436 mask 16 z124).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step124 : advance 7436 mask 16 z124 = some z125 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z126 : State := eval% ((advance 7436 mask 16 z125).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step125 : advance 7436 mask 16 z125 = some z126 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z127 : State := eval% ((advance 7436 mask 16 z126).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step126 : advance 7436 mask 16 z126 = some z127 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z128 : State := eval% ((advance 7436 mask 16 z127).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step127 : advance 7436 mask 16 z127 = some z128 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z129 : State := eval% ((advance 7436 mask 16 z128).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step128 : advance 7436 mask 16 z128 = some z129 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z130 : State := eval% ((advance 7436 mask 16 z129).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step129 : advance 7436 mask 16 z129 = some z130 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 : State := eval% ((advance 7436 mask 16 z130).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step130 : advance 7436 mask 16 z130 = some z131 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z132 : State := eval% ((advance 7436 mask 16 z131).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step131 : advance 7436 mask 16 z131 = some z132 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z133 : State := eval% ((advance 7436 mask 16 z132).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step132 : advance 7436 mask 16 z132 = some z133 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 : State := eval% ((advance 7436 mask 16 z133).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step133 : advance 7436 mask 16 z133 = some z134 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z135 : State := eval% ((advance 7436 mask 16 z134).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step134 : advance 7436 mask 16 z134 = some z135 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z136 : State := eval% ((advance 7436 mask 16 z135).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step135 : advance 7436 mask 16 z135 = some z136 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z137 : State := eval% ((advance 7436 mask 16 z136).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step136 : advance 7436 mask 16 z136 = some z137 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z138 : State := eval% ((advance 7436 mask 16 z137).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step137 : advance 7436 mask 16 z137 = some z138 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z139 : State := eval% ((advance 7436 mask 16 z138).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step138 : advance 7436 mask 16 z138 = some z139 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 : State := eval% ((advance 7436 mask 16 z139).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step139 : advance 7436 mask 16 z139 = some z140 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 : State := eval% ((advance 7436 mask 16 z140).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step140 : advance 7436 mask 16 z140 = some z141 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z142 : State := eval% ((advance 7436 mask 16 z141).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step141 : advance 7436 mask 16 z141 = some z142 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z143 : State := eval% ((advance 7436 mask 16 z142).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step142 : advance 7436 mask 16 z142 = some z143 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z144 : State := eval% ((advance 7436 mask 16 z143).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step143 : advance 7436 mask 16 z143 = some z144 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z145 : State := eval% ((advance 7436 mask 17 z144).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step144 : advance 7436 mask 17 z144 = some z145 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z146 : State := eval% ((advance 7436 mask 17 z145).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step145 : advance 7436 mask 17 z145 = some z146 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z147 : State := eval% ((advance 7436 mask 17 z146).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step146 : advance 7436 mask 17 z146 = some z147 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z148 : State := eval% ((advance 7436 mask 17 z147).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step147 : advance 7436 mask 17 z147 = some z148 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 : State := eval% ((advance 7436 mask 17 z148).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step148 : advance 7436 mask 17 z148 = some z149 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z150 : State := eval% ((advance 7436 mask 17 z149).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step149 : advance 7436 mask 17 z149 = some z150 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 : State := eval% ((advance 7436 mask 17 z150).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step150 : advance 7436 mask 17 z150 = some z151 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z152 : State := eval% ((advance 7436 mask 17 z151).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step151 : advance 7436 mask 17 z151 = some z152 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z153 : State := eval% ((advance 7436 mask 17 z152).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step152 : advance 7436 mask 17 z152 = some z153 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z154 : State := eval% ((advance 7436 mask 17 z153).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step153 : advance 7436 mask 17 z153 = some z154 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z155 : State := eval% ((advance 7436 mask 17 z154).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step154 : advance 7436 mask 17 z154 = some z155 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z156 : State := eval% ((advance 7436 mask 17 z155).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step155 : advance 7436 mask 17 z155 = some z156 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z157 : State := eval% ((advance 7436 mask 17 z156).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step156 : advance 7436 mask 17 z156 = some z157 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 : State := eval% ((advance 7436 mask 17 z157).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step157 : advance 7436 mask 17 z157 = some z158 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z159 : State := eval% ((advance 7436 mask 17 z158).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step158 : advance 7436 mask 17 z158 = some z159 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z160 : State := eval% ((advance 7436 mask 17 z159).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step159 : advance 7436 mask 17 z159 = some z160 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z161 : State := eval% ((advance 7436 mask 17 z160).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step160 : advance 7436 mask 17 z160 = some z161 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z162 : State := eval% ((advance 7436 mask 17 z161).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step161 : advance 7436 mask 17 z161 = some z162 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z163 : State := eval% ((advance 7436 mask 17 z162).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step162 : advance 7436 mask 17 z162 = some z163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z164 : State := eval% ((advance 7436 mask 18 z163).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step163 : advance 7436 mask 18 z163 = some z164 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z165 : State := eval% ((advance 7436 mask 18 z164).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step164 : advance 7436 mask 18 z164 = some z165 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z166 : State := eval% ((advance 7436 mask 18 z165).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step165 : advance 7436 mask 18 z165 = some z166 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 : State := eval% ((advance 7436 mask 18 z166).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step166 : advance 7436 mask 18 z166 = some z167 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z168 : State := eval% ((advance 7436 mask 18 z167).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step167 : advance 7436 mask 18 z167 = some z168 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z169 : State := eval% ((advance 7436 mask 18 z168).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step168 : advance 7436 mask 18 z168 = some z169 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z170 : State := eval% ((advance 7436 mask 18 z169).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step169 : advance 7436 mask 18 z169 = some z170 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z171 : State := eval% ((advance 7436 mask 18 z170).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step170 : advance 7436 mask 18 z170 = some z171 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z172 : State := eval% ((advance 7436 mask 18 z171).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step171 : advance 7436 mask 18 z171 = some z172 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 : State := eval% ((advance 7436 mask 18 z172).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step172 : advance 7436 mask 18 z172 = some z173 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 : State := eval% ((advance 7436 mask 18 z173).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step173 : advance 7436 mask 18 z173 = some z174 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z175 : State := eval% ((advance 7436 mask 18 z174).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step174 : advance 7436 mask 18 z174 = some z175 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 : State := eval% ((advance 7436 mask 18 z175).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step175 : advance 7436 mask 18 z175 = some z176 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z177 : State := eval% ((advance 7436 mask 18 z176).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step176 : advance 7436 mask 18 z176 = some z177 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 : State := eval% ((advance 7436 mask 18 z177).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step177 : advance 7436 mask 18 z177 = some z178 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 : State := eval% ((advance 7436 mask 19 z178).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step178 : advance 7436 mask 19 z178 = some z179 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 : State := eval% ((advance 7436 mask 19 z179).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step179 : advance 7436 mask 19 z179 = some z180 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z181 : State := eval% ((advance 7436 mask 19 z180).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step180 : advance 7436 mask 19 z180 = some z181 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 : State := eval% ((advance 7436 mask 19 z181).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step181 : advance 7436 mask 19 z181 = some z182 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 : State := eval% ((advance 7436 mask 19 z182).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step182 : advance 7436 mask 19 z182 = some z183 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 : State := eval% ((advance 7436 mask 19 z183).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step183 : advance 7436 mask 19 z183 = some z184 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z185 : State := eval% ((advance 7436 mask 19 z184).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step184 : advance 7436 mask 19 z184 = some z185 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 : State := eval% ((advance 7436 mask 19 z185).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step185 : advance 7436 mask 19 z185 = some z186 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z187 : State := eval% ((advance 7436 mask 19 z186).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step186 : advance 7436 mask 19 z186 = some z187 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z188 : State := eval% ((advance 7436 mask 19 z187).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step187 : advance 7436 mask 19 z187 = some z188 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z189 : State := eval% ((advance 7436 mask 19 z188).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step188 : advance 7436 mask 19 z188 = some z189 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z190 : State := eval% ((advance 7436 mask 19 z189).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step189 : advance 7436 mask 19 z189 = some z190 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z191 : State := eval% ((advance 7436 mask 19 z190).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step190 : advance 7436 mask 19 z190 = some z191 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 : State := eval% ((advance 7436 mask 19 z191).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step191 : advance 7436 mask 19 z191 = some z192 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 : State := eval% ((advance 7436 mask 20 z192).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step192 : advance 7436 mask 20 z192 = some z193 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z194 : State := eval% ((advance 7436 mask 20 z193).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step193 : advance 7436 mask 20 z193 = some z194 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 : State := eval% ((advance 7436 mask 20 z194).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step194 : advance 7436 mask 20 z194 = some z195 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z196 : State := eval% ((advance 7436 mask 20 z195).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step195 : advance 7436 mask 20 z195 = some z196 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z197 : State := eval% ((advance 7436 mask 20 z196).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step196 : advance 7436 mask 20 z196 = some z197 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z198 : State := eval% ((advance 7436 mask 20 z197).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step197 : advance 7436 mask 20 z197 = some z198 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z199 : State := eval% ((advance 7436 mask 20 z198).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step198 : advance 7436 mask 20 z198 = some z199 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z200 : State := eval% ((advance 7436 mask 20 z199).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step199 : advance 7436 mask 20 z199 = some z200 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z201 : State := eval% ((advance 7436 mask 20 z200).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step200 : advance 7436 mask 20 z200 = some z201 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z202 : State := eval% ((advance 7436 mask 20 z201).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step201 : advance 7436 mask 20 z201 = some z202 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z203 : State := eval% ((advance 7436 mask 20 z202).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step202 : advance 7436 mask 20 z202 = some z203 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 : State := eval% ((advance 7436 mask 21 z203).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step203 : advance 7436 mask 21 z203 = some z204 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 : State := eval% ((advance 7436 mask 21 z204).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step204 : advance 7436 mask 21 z204 = some z205 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z206 : State := eval% ((advance 7436 mask 21 z205).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step205 : advance 7436 mask 21 z205 = some z206 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z207 : State := eval% ((advance 7436 mask 21 z206).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step206 : advance 7436 mask 21 z206 = some z207 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z208 : State := eval% ((advance 7436 mask 21 z207).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step207 : advance 7436 mask 21 z207 = some z208 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z209 : State := eval% ((advance 7436 mask 21 z208).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step208 : advance 7436 mask 21 z208 = some z209 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z210 : State := eval% ((advance 7436 mask 21 z209).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step209 : advance 7436 mask 21 z209 = some z210 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z211 : State := eval% ((advance 7436 mask 21 z210).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step210 : advance 7436 mask 21 z210 = some z211 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z212 : State := eval% ((advance 7436 mask 21 z211).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step211 : advance 7436 mask 21 z211 = some z212 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z213 : State := eval% ((advance 7436 mask 21 z212).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step212 : advance 7436 mask 21 z212 = some z213 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 : State := eval% ((advance 7436 mask 22 z213).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step213 : advance 7436 mask 22 z213 = some z214 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z215 : State := eval% ((advance 7436 mask 22 z214).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step214 : advance 7436 mask 22 z214 = some z215 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z216 : State := eval% ((advance 7436 mask 22 z215).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step215 : advance 7436 mask 22 z215 = some z216 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 : State := eval% ((advance 7436 mask 22 z216).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step216 : advance 7436 mask 22 z216 = some z217 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 : State := eval% ((advance 7436 mask 22 z217).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step217 : advance 7436 mask 22 z217 = some z218 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z219 : State := eval% ((advance 7436 mask 22 z218).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step218 : advance 7436 mask 22 z218 = some z219 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 : State := eval% ((advance 7436 mask 22 z219).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step219 : advance 7436 mask 22 z219 = some z220 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z221 : State := eval% ((advance 7436 mask 22 z220).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step220 : advance 7436 mask 22 z220 = some z221 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z222 : State := eval% ((advance 7436 mask 22 z221).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step221 : advance 7436 mask 22 z221 = some z222 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z223 : State := eval% ((advance 7436 mask 23 z222).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step222 : advance 7436 mask 23 z222 = some z223 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z224 : State := eval% ((advance 7436 mask 23 z223).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step223 : advance 7436 mask 23 z223 = some z224 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z225 : State := eval% ((advance 7436 mask 23 z224).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step224 : advance 7436 mask 23 z224 = some z225 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z226 : State := eval% ((advance 7436 mask 23 z225).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step225 : advance 7436 mask 23 z225 = some z226 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z227 : State := eval% ((advance 7436 mask 23 z226).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step226 : advance 7436 mask 23 z226 = some z227 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z228 : State := eval% ((advance 7436 mask 23 z227).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step227 : advance 7436 mask 23 z227 = some z228 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z229 : State := eval% ((advance 7436 mask 23 z228).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step228 : advance 7436 mask 23 z228 = some z229 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z230 : State := eval% ((advance 7436 mask 23 z229).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step229 : advance 7436 mask 23 z229 = some z230 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z231 : State := eval% ((advance 7436 mask 24 z230).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step230 : advance 7436 mask 24 z230 = some z231 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z232 : State := eval% ((advance 7436 mask 24 z231).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step231 : advance 7436 mask 24 z231 = some z232 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z233 : State := eval% ((advance 7436 mask 24 z232).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step232 : advance 7436 mask 24 z232 = some z233 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z234 : State := eval% ((advance 7436 mask 24 z233).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step233 : advance 7436 mask 24 z233 = some z234 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 : State := eval% ((advance 7436 mask 24 z234).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step234 : advance 7436 mask 24 z234 = some z235 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z236 : State := eval% ((advance 7436 mask 24 z235).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step235 : advance 7436 mask 24 z235 = some z236 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z237 : State := eval% ((advance 7436 mask 25 z236).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step236 : advance 7436 mask 25 z236 = some z237 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z238 : State := eval% ((advance 7436 mask 25 z237).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step237 : advance 7436 mask 25 z237 = some z238 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 : State := eval% ((advance 7436 mask 25 z238).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step238 : advance 7436 mask 25 z238 = some z239 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 : State := eval% ((advance 7436 mask 25 z239).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step239 : advance 7436 mask 25 z239 = some z240 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z241 : State := eval% ((advance 7436 mask 25 z240).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step240 : advance 7436 mask 25 z240 = some z241 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 : State := eval% ((advance 7436 mask 25 z241).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step241 : advance 7436 mask 25 z241 = some z242 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z243 : State := eval% ((advance 7436 mask 26 z242).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step242 : advance 7436 mask 26 z242 = some z243 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z244 : State := eval% ((advance 7436 mask 26 z243).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step243 : advance 7436 mask 26 z243 = some z244 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z245 : State := eval% ((advance 7436 mask 26 z244).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step244 : advance 7436 mask 26 z244 = some z245 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z246 : State := eval% ((advance 7436 mask 26 z245).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step245 : advance 7436 mask 26 z245 = some z246 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z247 : State := eval% ((advance 7436 mask 26 z246).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step246 : advance 7436 mask 26 z246 = some z247 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z248 : State := eval% ((advance 7436 mask 26 z247).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step247 : advance 7436 mask 26 z247 = some z248 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z249 : State := eval% ((advance 7436 mask 27 z248).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step248 : advance 7436 mask 27 z248 = some z249 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z250 : State := eval% ((advance 7436 mask 27 z249).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step249 : advance 7436 mask 27 z249 = some z250 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 : State := eval% ((advance 7436 mask 27 z250).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step250 : advance 7436 mask 27 z250 = some z251 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z252 : State := eval% ((advance 7436 mask 27 z251).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step251 : advance 7436 mask 27 z251 = some z252 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z253 : State := eval% ((advance 7436 mask 28 z252).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step252 : advance 7436 mask 28 z252 = some z253 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z254 : State := eval% ((advance 7436 mask 28 z253).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step253 : advance 7436 mask 28 z253 = some z254 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z255 : State := eval% ((advance 7436 mask 28 z254).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step254 : advance 7436 mask 28 z254 = some z255 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z256 : State := eval% ((advance 7436 mask 28 z255).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step255 : advance 7436 mask 28 z255 = some z256 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z257 : State := eval% ((advance 7436 mask 28 z256).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step256 : advance 7436 mask 28 z256 = some z257 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z258 : State := eval% ((advance 7436 mask 29 z257).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step257 : advance 7436 mask 29 z257 = some z258 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z259 : State := eval% ((advance 7436 mask 29 z258).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step258 : advance 7436 mask 29 z258 = some z259 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z260 : State := eval% ((advance 7436 mask 29 z259).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step259 : advance 7436 mask 29 z259 = some z260 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z261 : State := eval% ((advance 7436 mask 30 z260).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step260 : advance 7436 mask 30 z260 = some z261 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z262 : State := eval% ((advance 7436 mask 30 z261).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step261 : advance 7436 mask 30 z261 = some z262 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z263 : State := eval% ((advance 7436 mask 30 z262).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step262 : advance 7436 mask 30 z262 = some z263 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z264 : State := eval% ((advance 7436 mask 30 z263).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step263 : advance 7436 mask 30 z263 = some z264 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z265 : State := eval% ((advance 7436 mask 31 z264).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step264 : advance 7436 mask 31 z264 = some z265 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 : State := eval% ((advance 7436 mask 31 z265).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step265 : advance 7436 mask 31 z265 = some z266 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z267 : State := eval% ((advance 7436 mask 31 z266).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step266 : advance 7436 mask 31 z266 = some z267 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z268 : State := eval% ((advance 7436 mask 32 z267).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step267 : advance 7436 mask 32 z267 = some z268 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z269 : State := eval% ((advance 7436 mask 32 z268).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step268 : advance 7436 mask 32 z268 = some z269 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z270 : State := eval% ((advance 7436 mask 32 z269).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step269 : advance 7436 mask 32 z269 = some z270 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z271 : State := eval% ((advance 7436 mask 33 z270).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step270 : advance 7436 mask 33 z270 = some z271 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z272 : State := eval% ((advance 7436 mask 33 z271).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step271 : advance 7436 mask 33 z271 = some z272 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 : State := eval% ((advance 7436 mask 33 z272).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step272 : advance 7436 mask 33 z272 = some z273 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 : State := eval% ((advance 7436 mask 34 z273).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step273 : advance 7436 mask 34 z273 = some z274 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z275 : State := eval% ((advance 7436 mask 34 z274).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step274 : advance 7436 mask 34 z274 = some z275 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z276 : State := eval% ((advance 7436 mask 35 z275).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step275 : advance 7436 mask 35 z275 = some z276 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z277 : State := eval% ((advance 7436 mask 35 z276).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step276 : advance 7436 mask 35 z276 = some z277 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z278 : State := eval% ((advance 7436 mask 36 z277).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step277 : advance 7436 mask 36 z277 = some z278 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 : State := eval% ((advance 7436 mask 36 z278).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step278 : advance 7436 mask 36 z278 = some z279 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 : State := eval% ((advance 7436 mask 37 z279).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step279 : advance 7436 mask 37 z279 = some z280 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z281 : State := eval% ((advance 7436 mask 37 z280).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step280 : advance 7436 mask 37 z280 = some z281 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z282 : State := eval% ((advance 7436 mask 38 z281).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step281 : advance 7436 mask 38 z281 = some z282 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z283 : State := eval% ((advance 7436 mask 38 z282).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step282 : advance 7436 mask 38 z282 = some z283 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 : State := eval% ((advance 7436 mask 39 z283).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step283 : advance 7436 mask 39 z283 = some z284 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 : State := eval% ((advance 7436 mask 40 z284).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step284 : advance 7436 mask 40 z284 = some z285 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z286 : State := eval% ((advance 7436 mask 40 z285).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step285 : advance 7436 mask 40 z285 = some z286 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z287 : State := eval% ((advance 7436 mask 41 z286).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step286 : advance 7436 mask 41 z286 = some z287 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 : State := eval% ((advance 7436 mask 42 z287).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step287 : advance 7436 mask 42 z287 = some z288 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z289 : State := eval% ((advance 7436 mask 42 z288).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step288 : advance 7436 mask 42 z288 = some z289 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z290 : State := eval% ((advance 7436 mask 43 z289).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step289 : advance 7436 mask 43 z289 = some z290 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z291 : State := eval% ((advance 7436 mask 44 z290).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step290 : advance 7436 mask 44 z290 = some z291 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 : State := eval% ((advance 7436 mask 45 z291).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step291 : advance 7436 mask 45 z291 = some z292 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z293 : State := eval% ((advance 7436 mask 46 z292).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step292 : advance 7436 mask 46 z292 = some z293 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z294 : State := eval% ((advance 7436 mask 47 z293).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step293 : advance 7436 mask 47 z293 = some z294 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z295 : State := eval% ((advance 7436 mask 48 z294).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step294 : advance 7436 mask 48 z294 = some z295 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z296 : State := eval% ((advance 7436 mask 49 z295).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step295 : advance 7436 mask 49 z295 = some z296 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z297 : State := eval% ((advance 7436 mask 51 z296).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step296 : advance 7436 mask 51 z296 = some z297 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z298 : State := eval% ((advance 7436 mask 52 z297).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step297 : advance 7436 mask 52 z297 = some z298 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z299 : State := eval% ((advance 7436 mask 54 z298).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step298 : advance 7436 mask 54 z298 = some z299 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z300 : State := eval% ((advance 7436 mask 55 z299).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step299 : advance 7436 mask 55 z299 = some z300 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 : State := eval% ((advance 7436 mask 57 z300).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step300 : advance 7436 mask 57 z300 = some z301 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z302 : State := eval% ((advance 7436 mask 59 z301).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step301 : advance 7436 mask 59 z301 = some z302 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 : State := eval% ((advance 7436 mask 62 z302).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step302 : advance 7436 mask 62 z302 = some z303 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z304 : State := eval% ((advance 7436 mask 64 z303).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step303 : advance 7436 mask 64 z303 = some z304 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z305 : State := eval% ((advance 7436 mask 67 z304).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step304 : advance 7436 mask 67 z304 = some z305 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z306 : State := eval% ((advance 7436 mask 70 z305).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step305 : advance 7436 mask 70 z305 = some z306 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z307 : State := eval% ((advance 7436 mask 74 z306).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step306 : advance 7436 mask 74 z306 = some z307 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z308 : State := eval% ((advance 7436 mask 79 z307).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step307 : advance 7436 mask 79 z307 = some z308 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z309 : State := eval% ((advance 7436 mask 84 z308).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step308 : advance 7436 mask 84 z308 = some z309 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z310 : State := eval% ((advance 7436 mask 91 z309).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step309 : advance 7436 mask 91 z309 = some z310 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z311 : State := eval% ((advance 7436 mask 99 z310).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step310 : advance 7436 mask 99 z310 = some z311 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z312 : State := eval% ((advance 7436 mask 111 z311).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step311 : advance 7436 mask 111 z311 = some z312 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z313 : State := eval% ((advance 7436 mask 127 z312).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step312 : advance 7436 mask 127 z312 = some z313 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 : State := eval% ((advance 7436 mask 153 z313).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step313 : advance 7436 mask 153 z313 = some z314 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z315 : State := eval% ((advance 7436 mask 202 z314).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step314 : advance 7436 mask 202 z314 = some z315 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z316 : State := eval% ((advance 7436 mask 275 z315).getD (0,0,0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step315 : advance 7436 mask 275 z315 = some z316 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lastStep : pass 7436 mask 1 z316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check : verify 11 26 26 122 P 7681 ops=true :=
  PivotSteps.verify_of_pass 11 26 26 122 P 7681 ops (by decide) (by decide)
    (PivotSteps.append 7436 mask 12 7669 z0 z1 step0 (PivotSteps.append 7436 mask 12 7657 z1 z2 step1 (PivotSteps.append 7436 mask 12 7645 z2 z3 step2 (PivotSteps.append 7436 mask 12 7633 z3 z4 step3 (PivotSteps.append 7436 mask 12 7621 z4 z5 step4 (PivotSteps.append 7436 mask 12 7609 z5 z6 step5 (PivotSteps.append 7436 mask 12 7597 z6 z7 step6 (PivotSteps.append 7436 mask 12 7585 z7 z8 step7 (PivotSteps.append 7436 mask 12 7573 z8 z9 step8 (PivotSteps.append 7436 mask 12 7561 z9 z10 step9 (PivotSteps.append 7436 mask 12 7549 z10 z11 step10 (PivotSteps.append 7436 mask 12 7537 z11 z12 step11 (PivotSteps.append 7436 mask 12 7525 z12 z13 step12 (PivotSteps.append 7436 mask 12 7513 z13 z14 step13 (PivotSteps.append 7436 mask 12 7501 z14 z15 step14 (PivotSteps.append 7436 mask 12 7489 z15 z16 step15 (PivotSteps.append 7436 mask 12 7477 z16 z17 step16 (PivotSteps.append 7436 mask 12 7465 z17 z18 step17 (PivotSteps.append 7436 mask 12 7453 z18 z19 step18 (PivotSteps.append 7436 mask 12 7441 z19 z20 step19 (PivotSteps.append 7436 mask 12 7429 z20 z21 step20 (PivotSteps.append 7436 mask 13 7416 z21 z22 step21 (PivotSteps.append 7436 mask 13 7403 z22 z23 step22 (PivotSteps.append 7436 mask 13 7390 z23 z24 step23 (PivotSteps.append 7436 mask 13 7377 z24 z25 step24 (PivotSteps.append 7436 mask 13 7364 z25 z26 step25 (PivotSteps.append 7436 mask 13 7351 z26 z27 step26 (PivotSteps.append 7436 mask 13 7338 z27 z28 step27 (PivotSteps.append 7436 mask 13 7325 z28 z29 step28 (PivotSteps.append 7436 mask 13 7312 z29 z30 step29 (PivotSteps.append 7436 mask 13 7299 z30 z31 step30 (PivotSteps.append 7436 mask 13 7286 z31 z32 step31 (PivotSteps.append 7436 mask 13 7273 z32 z33 step32 (PivotSteps.append 7436 mask 13 7260 z33 z34 step33 (PivotSteps.append 7436 mask 13 7247 z34 z35 step34 (PivotSteps.append 7436 mask 13 7234 z35 z36 step35 (PivotSteps.append 7436 mask 13 7221 z36 z37 step36 (PivotSteps.append 7436 mask 13 7208 z37 z38 step37 (PivotSteps.append 7436 mask 13 7195 z38 z39 step38 (PivotSteps.append 7436 mask 13 7182 z39 z40 step39 (PivotSteps.append 7436 mask 13 7169 z40 z41 step40 (PivotSteps.append 7436 mask 13 7156 z41 z42 step41 (PivotSteps.append 7436 mask 13 7143 z42 z43 step42 (PivotSteps.append 7436 mask 13 7130 z43 z44 step43 (PivotSteps.append 7436 mask 13 7117 z44 z45 step44 (PivotSteps.append 7436 mask 13 7104 z45 z46 step45 (PivotSteps.append 7436 mask 13 7091 z46 z47 step46 (PivotSteps.append 7436 mask 13 7078 z47 z48 step47 (PivotSteps.append 7436 mask 13 7065 z48 z49 step48 (PivotSteps.append 7436 mask 13 7052 z49 z50 step49 (PivotSteps.append 7436 mask 13 7039 z50 z51 step50 (PivotSteps.append 7436 mask 13 7026 z51 z52 step51 (PivotSteps.append 7436 mask 13 7013 z52 z53 step52 (PivotSteps.append 7436 mask 13 7000 z53 z54 step53 (PivotSteps.append 7436 mask 13 6987 z54 z55 step54 (PivotSteps.append 7436 mask 13 6974 z55 z56 step55 (PivotSteps.append 7436 mask 13 6961 z56 z57 step56 (PivotSteps.append 7436 mask 13 6948 z57 z58 step57 (PivotSteps.append 7436 mask 13 6935 z58 z59 step58 (PivotSteps.append 7436 mask 13 6922 z59 z60 step59 (PivotSteps.append 7436 mask 13 6909 z60 z61 step60 (PivotSteps.append 7436 mask 13 6896 z61 z62 step61 (PivotSteps.append 7436 mask 14 6882 z62 z63 step62 (PivotSteps.append 7436 mask 14 6868 z63 z64 step63 (PivotSteps.append 7436 mask 14 6854 z64 z65 step64 (PivotSteps.append 7436 mask 14 6840 z65 z66 step65 (PivotSteps.append 7436 mask 14 6826 z66 z67 step66 (PivotSteps.append 7436 mask 14 6812 z67 z68 step67 (PivotSteps.append 7436 mask 14 6798 z68 z69 step68 (PivotSteps.append 7436 mask 14 6784 z69 z70 step69 (PivotSteps.append 7436 mask 14 6770 z70 z71 step70 (PivotSteps.append 7436 mask 14 6756 z71 z72 step71 (PivotSteps.append 7436 mask 14 6742 z72 z73 step72 (PivotSteps.append 7436 mask 14 6728 z73 z74 step73 (PivotSteps.append 7436 mask 14 6714 z74 z75 step74 (PivotSteps.append 7436 mask 14 6700 z75 z76 step75 (PivotSteps.append 7436 mask 14 6686 z76 z77 step76 (PivotSteps.append 7436 mask 14 6672 z77 z78 step77 (PivotSteps.append 7436 mask 14 6658 z78 z79 step78 (PivotSteps.append 7436 mask 14 6644 z79 z80 step79 (PivotSteps.append 7436 mask 14 6630 z80 z81 step80 (PivotSteps.append 7436 mask 14 6616 z81 z82 step81 (PivotSteps.append 7436 mask 14 6602 z82 z83 step82 (PivotSteps.append 7436 mask 14 6588 z83 z84 step83 (PivotSteps.append 7436 mask 14 6574 z84 z85 step84 (PivotSteps.append 7436 mask 14 6560 z85 z86 step85 (PivotSteps.append 7436 mask 14 6546 z86 z87 step86 (PivotSteps.append 7436 mask 14 6532 z87 z88 step87 (PivotSteps.append 7436 mask 14 6518 z88 z89 step88 (PivotSteps.append 7436 mask 14 6504 z89 z90 step89 (PivotSteps.append 7436 mask 14 6490 z90 z91 step90 (PivotSteps.append 7436 mask 14 6476 z91 z92 step91 (PivotSteps.append 7436 mask 14 6462 z92 z93 step92 (PivotSteps.append 7436 mask 14 6448 z93 z94 step93 (PivotSteps.append 7436 mask 14 6434 z94 z95 step94 (PivotSteps.append 7436 mask 15 6419 z95 z96 step95 (PivotSteps.append 7436 mask 15 6404 z96 z97 step96 (PivotSteps.append 7436 mask 15 6389 z97 z98 step97 (PivotSteps.append 7436 mask 15 6374 z98 z99 step98 (PivotSteps.append 7436 mask 15 6359 z99 z100 step99 (PivotSteps.append 7436 mask 15 6344 z100 z101 step100 (PivotSteps.append 7436 mask 15 6329 z101 z102 step101 (PivotSteps.append 7436 mask 15 6314 z102 z103 step102 (PivotSteps.append 7436 mask 15 6299 z103 z104 step103 (PivotSteps.append 7436 mask 15 6284 z104 z105 step104 (PivotSteps.append 7436 mask 15 6269 z105 z106 step105 (PivotSteps.append 7436 mask 15 6254 z106 z107 step106 (PivotSteps.append 7436 mask 15 6239 z107 z108 step107 (PivotSteps.append 7436 mask 15 6224 z108 z109 step108 (PivotSteps.append 7436 mask 15 6209 z109 z110 step109 (PivotSteps.append 7436 mask 15 6194 z110 z111 step110 (PivotSteps.append 7436 mask 15 6179 z111 z112 step111 (PivotSteps.append 7436 mask 15 6164 z112 z113 step112 (PivotSteps.append 7436 mask 15 6149 z113 z114 step113 (PivotSteps.append 7436 mask 15 6134 z114 z115 step114 (PivotSteps.append 7436 mask 15 6119 z115 z116 step115 (PivotSteps.append 7436 mask 15 6104 z116 z117 step116 (PivotSteps.append 7436 mask 15 6089 z117 z118 step117 (PivotSteps.append 7436 mask 15 6074 z118 z119 step118 (PivotSteps.append 7436 mask 15 6059 z119 z120 step119 (PivotSteps.append 7436 mask 15 6044 z120 z121 step120 (PivotSteps.append 7436 mask 15 6029 z121 z122 step121 (PivotSteps.append 7436 mask 16 6013 z122 z123 step122 (PivotSteps.append 7436 mask 16 5997 z123 z124 step123 (PivotSteps.append 7436 mask 16 5981 z124 z125 step124 (PivotSteps.append 7436 mask 16 5965 z125 z126 step125 (PivotSteps.append 7436 mask 16 5949 z126 z127 step126 (PivotSteps.append 7436 mask 16 5933 z127 z128 step127 (PivotSteps.append 7436 mask 16 5917 z128 z129 step128 (PivotSteps.append 7436 mask 16 5901 z129 z130 step129 (PivotSteps.append 7436 mask 16 5885 z130 z131 step130 (PivotSteps.append 7436 mask 16 5869 z131 z132 step131 (PivotSteps.append 7436 mask 16 5853 z132 z133 step132 (PivotSteps.append 7436 mask 16 5837 z133 z134 step133 (PivotSteps.append 7436 mask 16 5821 z134 z135 step134 (PivotSteps.append 7436 mask 16 5805 z135 z136 step135 (PivotSteps.append 7436 mask 16 5789 z136 z137 step136 (PivotSteps.append 7436 mask 16 5773 z137 z138 step137 (PivotSteps.append 7436 mask 16 5757 z138 z139 step138 (PivotSteps.append 7436 mask 16 5741 z139 z140 step139 (PivotSteps.append 7436 mask 16 5725 z140 z141 step140 (PivotSteps.append 7436 mask 16 5709 z141 z142 step141 (PivotSteps.append 7436 mask 16 5693 z142 z143 step142 (PivotSteps.append 7436 mask 16 5677 z143 z144 step143 (PivotSteps.append 7436 mask 17 5660 z144 z145 step144 (PivotSteps.append 7436 mask 17 5643 z145 z146 step145 (PivotSteps.append 7436 mask 17 5626 z146 z147 step146 (PivotSteps.append 7436 mask 17 5609 z147 z148 step147 (PivotSteps.append 7436 mask 17 5592 z148 z149 step148 (PivotSteps.append 7436 mask 17 5575 z149 z150 step149 (PivotSteps.append 7436 mask 17 5558 z150 z151 step150 (PivotSteps.append 7436 mask 17 5541 z151 z152 step151 (PivotSteps.append 7436 mask 17 5524 z152 z153 step152 (PivotSteps.append 7436 mask 17 5507 z153 z154 step153 (PivotSteps.append 7436 mask 17 5490 z154 z155 step154 (PivotSteps.append 7436 mask 17 5473 z155 z156 step155 (PivotSteps.append 7436 mask 17 5456 z156 z157 step156 (PivotSteps.append 7436 mask 17 5439 z157 z158 step157 (PivotSteps.append 7436 mask 17 5422 z158 z159 step158 (PivotSteps.append 7436 mask 17 5405 z159 z160 step159 (PivotSteps.append 7436 mask 17 5388 z160 z161 step160 (PivotSteps.append 7436 mask 17 5371 z161 z162 step161 (PivotSteps.append 7436 mask 17 5354 z162 z163 step162 (PivotSteps.append 7436 mask 18 5336 z163 z164 step163 (PivotSteps.append 7436 mask 18 5318 z164 z165 step164 (PivotSteps.append 7436 mask 18 5300 z165 z166 step165 (PivotSteps.append 7436 mask 18 5282 z166 z167 step166 (PivotSteps.append 7436 mask 18 5264 z167 z168 step167 (PivotSteps.append 7436 mask 18 5246 z168 z169 step168 (PivotSteps.append 7436 mask 18 5228 z169 z170 step169 (PivotSteps.append 7436 mask 18 5210 z170 z171 step170 (PivotSteps.append 7436 mask 18 5192 z171 z172 step171 (PivotSteps.append 7436 mask 18 5174 z172 z173 step172 (PivotSteps.append 7436 mask 18 5156 z173 z174 step173 (PivotSteps.append 7436 mask 18 5138 z174 z175 step174 (PivotSteps.append 7436 mask 18 5120 z175 z176 step175 (PivotSteps.append 7436 mask 18 5102 z176 z177 step176 (PivotSteps.append 7436 mask 18 5084 z177 z178 step177 (PivotSteps.append 7436 mask 19 5065 z178 z179 step178 (PivotSteps.append 7436 mask 19 5046 z179 z180 step179 (PivotSteps.append 7436 mask 19 5027 z180 z181 step180 (PivotSteps.append 7436 mask 19 5008 z181 z182 step181 (PivotSteps.append 7436 mask 19 4989 z182 z183 step182 (PivotSteps.append 7436 mask 19 4970 z183 z184 step183 (PivotSteps.append 7436 mask 19 4951 z184 z185 step184 (PivotSteps.append 7436 mask 19 4932 z185 z186 step185 (PivotSteps.append 7436 mask 19 4913 z186 z187 step186 (PivotSteps.append 7436 mask 19 4894 z187 z188 step187 (PivotSteps.append 7436 mask 19 4875 z188 z189 step188 (PivotSteps.append 7436 mask 19 4856 z189 z190 step189 (PivotSteps.append 7436 mask 19 4837 z190 z191 step190 (PivotSteps.append 7436 mask 19 4818 z191 z192 step191 (PivotSteps.append 7436 mask 20 4798 z192 z193 step192 (PivotSteps.append 7436 mask 20 4778 z193 z194 step193 (PivotSteps.append 7436 mask 20 4758 z194 z195 step194 (PivotSteps.append 7436 mask 20 4738 z195 z196 step195 (PivotSteps.append 7436 mask 20 4718 z196 z197 step196 (PivotSteps.append 7436 mask 20 4698 z197 z198 step197 (PivotSteps.append 7436 mask 20 4678 z198 z199 step198 (PivotSteps.append 7436 mask 20 4658 z199 z200 step199 (PivotSteps.append 7436 mask 20 4638 z200 z201 step200 (PivotSteps.append 7436 mask 20 4618 z201 z202 step201 (PivotSteps.append 7436 mask 20 4598 z202 z203 step202 (PivotSteps.append 7436 mask 21 4577 z203 z204 step203 (PivotSteps.append 7436 mask 21 4556 z204 z205 step204 (PivotSteps.append 7436 mask 21 4535 z205 z206 step205 (PivotSteps.append 7436 mask 21 4514 z206 z207 step206 (PivotSteps.append 7436 mask 21 4493 z207 z208 step207 (PivotSteps.append 7436 mask 21 4472 z208 z209 step208 (PivotSteps.append 7436 mask 21 4451 z209 z210 step209 (PivotSteps.append 7436 mask 21 4430 z210 z211 step210 (PivotSteps.append 7436 mask 21 4409 z211 z212 step211 (PivotSteps.append 7436 mask 21 4388 z212 z213 step212 (PivotSteps.append 7436 mask 22 4366 z213 z214 step213 (PivotSteps.append 7436 mask 22 4344 z214 z215 step214 (PivotSteps.append 7436 mask 22 4322 z215 z216 step215 (PivotSteps.append 7436 mask 22 4300 z216 z217 step216 (PivotSteps.append 7436 mask 22 4278 z217 z218 step217 (PivotSteps.append 7436 mask 22 4256 z218 z219 step218 (PivotSteps.append 7436 mask 22 4234 z219 z220 step219 (PivotSteps.append 7436 mask 22 4212 z220 z221 step220 (PivotSteps.append 7436 mask 22 4190 z221 z222 step221 (PivotSteps.append 7436 mask 23 4167 z222 z223 step222 (PivotSteps.append 7436 mask 23 4144 z223 z224 step223 (PivotSteps.append 7436 mask 23 4121 z224 z225 step224 (PivotSteps.append 7436 mask 23 4098 z225 z226 step225 (PivotSteps.append 7436 mask 23 4075 z226 z227 step226 (PivotSteps.append 7436 mask 23 4052 z227 z228 step227 (PivotSteps.append 7436 mask 23 4029 z228 z229 step228 (PivotSteps.append 7436 mask 23 4006 z229 z230 step229 (PivotSteps.append 7436 mask 24 3982 z230 z231 step230 (PivotSteps.append 7436 mask 24 3958 z231 z232 step231 (PivotSteps.append 7436 mask 24 3934 z232 z233 step232 (PivotSteps.append 7436 mask 24 3910 z233 z234 step233 (PivotSteps.append 7436 mask 24 3886 z234 z235 step234 (PivotSteps.append 7436 mask 24 3862 z235 z236 step235 (PivotSteps.append 7436 mask 25 3837 z236 z237 step236 (PivotSteps.append 7436 mask 25 3812 z237 z238 step237 (PivotSteps.append 7436 mask 25 3787 z238 z239 step238 (PivotSteps.append 7436 mask 25 3762 z239 z240 step239 (PivotSteps.append 7436 mask 25 3737 z240 z241 step240 (PivotSteps.append 7436 mask 25 3712 z241 z242 step241 (PivotSteps.append 7436 mask 26 3686 z242 z243 step242 (PivotSteps.append 7436 mask 26 3660 z243 z244 step243 (PivotSteps.append 7436 mask 26 3634 z244 z245 step244 (PivotSteps.append 7436 mask 26 3608 z245 z246 step245 (PivotSteps.append 7436 mask 26 3582 z246 z247 step246 (PivotSteps.append 7436 mask 26 3556 z247 z248 step247 (PivotSteps.append 7436 mask 27 3529 z248 z249 step248 (PivotSteps.append 7436 mask 27 3502 z249 z250 step249 (PivotSteps.append 7436 mask 27 3475 z250 z251 step250 (PivotSteps.append 7436 mask 27 3448 z251 z252 step251 (PivotSteps.append 7436 mask 28 3420 z252 z253 step252 (PivotSteps.append 7436 mask 28 3392 z253 z254 step253 (PivotSteps.append 7436 mask 28 3364 z254 z255 step254 (PivotSteps.append 7436 mask 28 3336 z255 z256 step255 (PivotSteps.append 7436 mask 28 3308 z256 z257 step256 (PivotSteps.append 7436 mask 29 3279 z257 z258 step257 (PivotSteps.append 7436 mask 29 3250 z258 z259 step258 (PivotSteps.append 7436 mask 29 3221 z259 z260 step259 (PivotSteps.append 7436 mask 30 3191 z260 z261 step260 (PivotSteps.append 7436 mask 30 3161 z261 z262 step261 (PivotSteps.append 7436 mask 30 3131 z262 z263 step262 (PivotSteps.append 7436 mask 30 3101 z263 z264 step263 (PivotSteps.append 7436 mask 31 3070 z264 z265 step264 (PivotSteps.append 7436 mask 31 3039 z265 z266 step265 (PivotSteps.append 7436 mask 31 3008 z266 z267 step266 (PivotSteps.append 7436 mask 32 2976 z267 z268 step267 (PivotSteps.append 7436 mask 32 2944 z268 z269 step268 (PivotSteps.append 7436 mask 32 2912 z269 z270 step269 (PivotSteps.append 7436 mask 33 2879 z270 z271 step270 (PivotSteps.append 7436 mask 33 2846 z271 z272 step271 (PivotSteps.append 7436 mask 33 2813 z272 z273 step272 (PivotSteps.append 7436 mask 34 2779 z273 z274 step273 (PivotSteps.append 7436 mask 34 2745 z274 z275 step274 (PivotSteps.append 7436 mask 35 2710 z275 z276 step275 (PivotSteps.append 7436 mask 35 2675 z276 z277 step276 (PivotSteps.append 7436 mask 36 2639 z277 z278 step277 (PivotSteps.append 7436 mask 36 2603 z278 z279 step278 (PivotSteps.append 7436 mask 37 2566 z279 z280 step279 (PivotSteps.append 7436 mask 37 2529 z280 z281 step280 (PivotSteps.append 7436 mask 38 2491 z281 z282 step281 (PivotSteps.append 7436 mask 38 2453 z282 z283 step282 (PivotSteps.append 7436 mask 39 2414 z283 z284 step283 (PivotSteps.append 7436 mask 40 2374 z284 z285 step284 (PivotSteps.append 7436 mask 40 2334 z285 z286 step285 (PivotSteps.append 7436 mask 41 2293 z286 z287 step286 (PivotSteps.append 7436 mask 42 2251 z287 z288 step287 (PivotSteps.append 7436 mask 42 2209 z288 z289 step288 (PivotSteps.append 7436 mask 43 2166 z289 z290 step289 (PivotSteps.append 7436 mask 44 2122 z290 z291 step290 (PivotSteps.append 7436 mask 45 2077 z291 z292 step291 (PivotSteps.append 7436 mask 46 2031 z292 z293 step292 (PivotSteps.append 7436 mask 47 1984 z293 z294 step293 (PivotSteps.append 7436 mask 48 1936 z294 z295 step294 (PivotSteps.append 7436 mask 49 1887 z295 z296 step295 (PivotSteps.append 7436 mask 51 1836 z296 z297 step296 (PivotSteps.append 7436 mask 52 1784 z297 z298 step297 (PivotSteps.append 7436 mask 54 1730 z298 z299 step298 (PivotSteps.append 7436 mask 55 1675 z299 z300 step299 (PivotSteps.append 7436 mask 57 1618 z300 z301 step300 (PivotSteps.append 7436 mask 59 1559 z301 z302 step301 (PivotSteps.append 7436 mask 62 1497 z302 z303 step302 (PivotSteps.append 7436 mask 64 1433 z303 z304 step303 (PivotSteps.append 7436 mask 67 1366 z304 z305 step304 (PivotSteps.append 7436 mask 70 1296 z305 z306 step305 (PivotSteps.append 7436 mask 74 1222 z306 z307 step306 (PivotSteps.append 7436 mask 79 1143 z307 z308 step307 (PivotSteps.append 7436 mask 84 1059 z308 z309 step308 (PivotSteps.append 7436 mask 91 968 z309 z310 step309 (PivotSteps.append 7436 mask 99 869 z310 z311 step310 (PivotSteps.append 7436 mask 111 758 z311 z312 step311 (PivotSteps.append 7436 mask 127 631 z312 z313 step312 (PivotSteps.append 7436 mask 153 478 z313 z314 step313 (PivotSteps.append 7436 mask 202 276 z314 z315 step314 (PivotSteps.append 7436 mask 275 1 z315 z316 step315 lastStep))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Friedland.Binary.Ex7436

namespace ResearchVerification.Friedland.SquareH2.Smaller
open SquareWidthAnchors
open _root_.Friedland.Binary

theorem witness7488 : BoundedSquare 13 24 :=
  LiftTwo.bounded 13 24 Ex7488.P 7745 Ex7488.ops (by decide) (by decide) Ex7488.check

theorem witness7436 : BoundedSquare 11 26 :=
  LiftTwo.bounded 11 26 Ex7436.P 7681 Ex7436.ops (by decide) (by decide) Ex7436.check

end ResearchVerification.Friedland.SquareH2.Smaller
open ResearchVerification.Friedland.SquareH2.Smaller

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness7488
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact witness7436
