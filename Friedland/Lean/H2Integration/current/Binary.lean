import Mathlib.Tactic.Eval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

section

namespace Friedland.Word
open scoped BigOperators
abbrev K := ZMod 8191
abbrev B : ℕ := 2^39
def digit (x i : ℕ) := (x >>> (39*i)) % B

theorem base_pos : 0<B := by decide
theorem digit_zero (x : ℕ) : digit x 0=x%B := by simp [digit]
theorem digit_succ (x i : ℕ) : digit x (i+1)=digit (x/B) i := by
  unfold digit
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ, Nat.add_comm _ 39,pow_add]
theorem digit_lt (x i : ℕ) : digit x i<B := Nat.mod_lt _ base_pos

def pack : (n : ℕ) → (Fin n → ℕ) → ℕ
 | 0,_ => 0
 | n+1,f => f 0+B*pack n (fun i => f i.succ)

theorem digit_pack (n : ℕ) (f : Fin n → ℕ) (h : ∀ j, f j<B) (i : Fin n) :
    digit (pack n f) i.val=f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pack,digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [Fin.val_succ,digit_succ,pack,Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt (h 0),zero_add]
      exact ih _ (fun j => h j.succ) i

theorem digit_ax (x y a n : ℕ)
    (h : ∀ i, i<n → digit x i + a*digit y i < B) (i : ℕ) (hi : i<n) :
    digit (x+a*y) i=digit x i+a*digit y i := by
  induction i generalizing x y n with
  | zero =>
    have hh:=h 0 hi
    simp only [digit_zero] at *
    have eq : x+a*y=x%B+a*(y%B)+B*(x/B+a*(y/B)) := by
      calc
        _ = x%B+B*(x/B)+a*(y%B+B*(y/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [digit_zero] at h0
    have eq : x+a*y=x%B+a*(y%B)+B*(x/B+a*(y/B)) := by
      calc
        _ = x%B+B*(x/B)+a*(y%B+B*(y/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    have dv : (x+a*y)/B = x/B+a*(y/B) := by
      rw [eq,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt h0,zero_add]
    rw [digit_succ,dv,digit_succ,digit_succ]
    apply ih _ _ (n-1) _ (by omega)
    intro j hj
    rw [← digit_succ,← digit_succ]
    exact h _ (by omega)

theorem digit_add (x y n : ℕ)
    (h : ∀ i,i<n → digit x i+digit y i<B) (i : ℕ) (hi : i<n) :
    digit (x+y) i=digit x i+digit y i := by
  simpa using digit_ax x y 1 n (by simpa using h) i hi

theorem digit_zero_word (i : ℕ) : digit 0 i=0 := by simp [digit]

theorem digit_mul (a y n : ℕ)
    (h : ∀ i,i<n → a*digit y i<B) (i : ℕ) (hi : i<n) :
    digit (a*y) i=a*digit y i := by
  simpa only [digit_zero_word,zero_add] using
    digit_ax 0 y a n (by simpa only [digit_zero_word,zero_add] using h) i hi

theorem sh_and (x y k : ℕ) : (x &&& y) >>> k = (x >>> k) &&& (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  simp only [Nat.testBit_shiftRight,Nat.testBit_and,implies_true]
theorem sh_or (x y k : ℕ) : (x ||| y) >>> k = (x >>> k) ||| (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  simp only [Nat.testBit_shiftRight,Nat.testBit_or,implies_true]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i=digit x i &&& digit y i := by
  simp only [digit,sh_and,B,Nat.and_mod_two_pow]

theorem digit_or (x y i : ℕ) : digit (x ||| y) i=digit x i ||| digit y i := by
  simp only [digit,sh_or,B,Nat.or_mod_two_pow]

theorem digit_shift (x i r : ℕ) (hr : r≤26) :
    digit (x >>> r) i % 8192=digit x i / 2^r % 8192 := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8192 ∣ B),mul_comm (2^r),
    ← Nat.div_div_eq_div_mul]
  have hb : B = 2^r * 2^(39-r) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [hb,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (show 8192 ∣ 2^(39-r) from pow_dvd_pow 2 (show 13≤39-r by omega))]
end Friedland.Word
end

section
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
end

section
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

theorem w_line (w m i : ℕ) (hw : 0<w) (hi : i<m) : word w (line w m) i=1 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [line]
    cases i with
    | zero => exact (w_pair _ _ _ (w_one w hw)).1
    | succ i =>
      rw [w_step,(w_pair _ _ _ (w_one w hw)).2]
      exact ih i (by omega)

theorem w_mul (w a x m : ℕ) (h : ∀ i,i<m → word w x i*a<base w)
    (i : ℕ) (hi : i<m) : word w (x*a) i=word w x i*a := by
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

theorem w_mask (w x m i j : ℕ) (hw : 0<w) (hi : i<m) (hj : j<w) :
    word w ((x >>> j) &&& line w m) i =
    if (word w x i).testBit j then 1 else 0 := by
  rw [w_and,w_line _ _ _ hw hi,Nat.and_one_is_mod,w_bit _ _ _ _ hj]
  have eq : (word w (x >>> j) i).testBit 0=x.testBit (w*i+j) := by
    rw [w_bit _ _ _ _ hw,Nat.testBit_shiftRight,Nat.add_zero,add_comm j]
  simp only [← eq,Nat.testBit_zero,decide_eq_true_eq]
  split <;> omega

theorem w_clean (w x m i j : ℕ) (hw : 0<w) (hi : i<m) (hj : j<w) :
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
end

section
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
    (hx : ∀ i,i<m → Ok v used (word w x i))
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
end

section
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
end

section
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

theorem spread_digit (w m x y i : ℕ) (hy : y<base w) (hi : i<m) :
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

theorem spread_bit (w m x y i j : ℕ) (hy : y<base w) (hi : i<m) (hj : j<w) :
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
    (m s i : ℕ) (hi : i<m) : word w (catRows w f m s) i=f (s+i) := by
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
end

section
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
end

section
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
end

section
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
end

section

namespace Friedland.Binary

def mark (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | d+1,s,t =>
    let e := 1 <<< (t % 4096)
    (if f s == e then e else 0) ||| mark f d (s+1) (t >>> 12)

theorem mark_sound {w : ℕ} (v : Fin w → F) (f : ℕ → ℕ) (d s t : ℕ)
    (hv : ∀ j, s ≤ j → j < s+d → value v (f j)=0) (k : Fin w)
    (h : (mark f d s t).testBit k.val=true) : v k=0 := by
  induction d generalizing s t with
  | zero => simp [mark] at h
  | succ d ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next he =>
        have hs := hv s le_rfl (by omega)
        rw [eq_of_beq he] at hs
        simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        simp only [Nat.shiftLeft_eq,one_mul,h,value,coeff,Nat.testBit_two_pow,
          decide_eq_true_eq,Fin.val_inj] at hs
        simpa using hs
      next => simp at h
    · exact ih (s+1) _ (fun j l u => hv j (by omega) (by omega)) h

def keep (w q : ℕ) := (((1 <<< w)-1) ^^^ q) % (1 <<< w)

theorem keep_bit {w : ℕ} (q : ℕ) (k : Fin w) :
    (keep w q).testBit k.val = !(q.testBit k.val) := by
  simp [keep,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,k.isLt,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one]

theorem kept {w : ℕ} (v : Fin w → F) (q x : ℕ)
    (hv : ∀ k : Fin w, q.testBit k.val=true → v k=0)
    (hx : value v x=0) : Ok v q (x &&& keep w q) := by
  constructor
  · refine Eq.trans ?_ hx
    apply Finset.sum_congr rfl
    intro i _
    cases h : q.testBit i.val with
    | true => simp [hv i h]
    | false => simp [coeff,Nat.testBit_and,keep_bit,h]
  · intro i hi
    simp [Nat.testBit_and,keep_bit,hi]

def trimmed (a b c r : ℕ) (P : Array Point) (s t m op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (s*d)
  decide (s ≤ r ∧ m ≤ s*d) && sweep w mask m
    (groupRows w d f s 0 &&& (mask * keep w q)) op q

theorem trim_kernel (a b c r : ℕ) (P : Array Point) (s t m op : ℕ)
    (hw : 0<a*(b*c)) (hc : trimmed a b c r P s t m op=true)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  let w := a*(b*c)
  let d := a+(b+c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  have he (i : ℕ) (hi : i<r*d) : value v (f i)=0 := by
    refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff,Matrix.map_apply,jac,f,apply_ite,map_one,map_zero]
  simp only [trimmed,geo_eq _ _ hw,Bool.and_eq_true,decide_eq_true_eq,grouped] at hc
  obtain ⟨⟨hs,hm⟩,hc⟩ := hc
  have hl := Nat.mul_le_mul_right d hs
  have hq : ∀ k : Fin w,q.testBit k.val=true → v k=0 :=
    mark_sound v f _ _ _ (fun j _ u => he j (by omega))
  have hm' (i : ℕ) (hi : i<s*d) : word w (line w (s*d)) i * keep w q < base w := by
    rw [w_line _ _ _ hw hi,one_mul]
    simp only [keep,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  funext k
  change v k=0
  cases hk : q.testBit k.val with
  | true => exact hq k hk
  | false =>
    refine sweep_sound v hw (s*d) m _ op q hm ?_ hc k hk
    intro i hi
    have hi' : i<s*d := lt_of_lt_of_le hi hm
    rw [w_and,w_mul _ _ _ _ hm' i hi',w_line _ _ _ hw hi',one_mul,
        row_at _ _ (row_lt a b c P) _ _ _ hi',zero_add]
    exact kept v q _ hq (he i (lt_of_lt_of_le hi' hl))
end Friedland.Binary
end

section
namespace Friedland.Binary

def selected (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (12*i))%4096)%(r*d))
  decide (s ≤ r ∧ 0<r*d) && sweep w mask (k*len)
    (groupRows w len g k 0 &&& (mask * keep w q)) op q

theorem selected_kernel (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hw : 0<a*(b*c)) (hc : selected a b c r P s t k cols len op=true)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  let w := a*(b*c)
  let d := a+(b+c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  have he (i : ℕ) (hi : i<r*d) : value v (f i)=0 := by
    refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff,Matrix.map_apply,jac,f,apply_ite,map_one,map_zero]
  simp only [selected,geo_eq _ _ hw,Bool.and_eq_true,decide_eq_true_eq,grouped] at hc
  obtain ⟨⟨hs,hm⟩,hc⟩ := hc
  have hl := Nat.mul_le_mul_right d hs
  let g := fun i => f (((cols >>> (12*i))%4096)%(r*d))
  have gl : ∀ i,g i<base w := fun i => row_lt a b c P _
  have hq : ∀ l : Fin w,q.testBit l.val=true → v l=0 :=
    mark_sound v f _ _ _ (fun j _ u => he j (by omega))
  have hm' (i : ℕ) (hi : i<k*len) : word w (line w (k*len)) i * keep w q < base w := by
    rw [w_line _ _ _ hw hi,one_mul]
    simp only [keep,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  funext l
  change v l=0
  cases hk : q.testBit l.val with
  | true => exact hq l hk
  | false =>
    refine sweep_sound v hw (k*len) (k*len) _ op q le_rfl ?_ hc l hk
    intro i hi
    have hi' : i<k*len := hi
    rw [w_and,w_mul _ _ _ _ hm' i hi',w_line _ _ _ hw hi',one_mul,
        row_at _ g gl _ _ _ hi',zero_add]
    exact kept v q _ hq (he _ (Nat.mod_lt _ hm))
end Friedland.Binary
end

section
namespace Friedland.Binary.PivotSteps
abbrev State := ℕ × ℕ × ℕ

def advance (w mask : ℕ) : ℕ → State → Option State
  | 0, z => some z
  | n+1, (x,ops,used) =>
    let j := ops % 4096
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 12,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 12,used)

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
    by_cases hj : op % 4096 < w
    · simp only [hj,↓reduceIte] at h ⊢
      split at h
      next hp =>
        apply Bool.and_eq_true_iff.mpr
        exact ⟨hp,ih _ h⟩
      next => contradiction
    · simp only [hj,↓reduceIte] at h ⊢
      exact ih _ h

def start (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : State :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (12*i))%4096)%(r*d))
  (groupRows w len g k 0 &&& (mask * keep w q),op,q)

theorem select (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hs : s≤r ∧ 0<r*(a+(b+c)))
    (h : pass (a*(b*c)) (geometric (a*(b*c)) (k*len)) (k*len)
      (start a b c r P s t k cols len op)=true) :
    selected a b c r P s t k cols len op=true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs,h⟩

end Friedland.Binary.PivotSteps
end

section
namespace Friedland.Binary.Wide
set_option maxHeartbeats 1700000
variable {w : ℕ}
def sweep (w mask : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, used => used == (1 <<< w) - 1
  | m+1, x, ops, used =>
    let j := ops % 16777216
    if j < w then
      (word w x 0).testBit j &&
      sweep w mask m (clean w mask x j >>> w) (ops >>> 24) (used ||| (1 <<< j))
    else sweep w mask m (x >>> w) (ops >>> 24) used

theorem sweep_sound (v : Fin w → F) (hw : 0<w) (M m x ops used : ℕ) (hm : m ≤ M)
    (hx : ∀ i,i<m → Ok v used (word w x i))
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

def mark (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | d+1,s,t =>
    let e := 1 <<< (t % 16777216)
    (if f s == e then e else 0) ||| mark f d (s+1) (t >>> 24)

theorem mark_sound {w : ℕ} (v : Fin w → F) (f : ℕ → ℕ) (d s t : ℕ)
    (hv : ∀ j, s ≤ j → j < s+d → value v (f j)=0) (k : Fin w)
    (h : (mark f d s t).testBit k.val=true) : v k=0 := by
  induction d generalizing s t with
  | zero => simp [mark] at h
  | succ d ih =>
    simp only [mark,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next he =>
        have hs := hv s le_rfl (by omega)
        rw [eq_of_beq he] at hs
        simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        simp only [Nat.shiftLeft_eq,one_mul,h,value,coeff,Nat.testBit_two_pow,
          decide_eq_true_eq,Fin.val_inj] at hs
        simpa using hs
      next => simp at h
    · exact ih (s+1) _ (fun j l u => hv j (by omega) (by omega)) h

def selected (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : Bool :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (24*i))%16777216)%(r*d))
  decide (s ≤ r ∧ 0<r*d) && sweep w mask (k*len)
    (groupRows w len g k 0 &&& (mask * keep w q)) op q

theorem selected_kernel (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hw : 0<a*(b*c)) (hc : selected a b c r P s t k cols len op=true)
    (v : Fin (a*(b*c)) → F) (hv : ((jac a b c r P).map (Int.castRingHom F)).mulVec v=0) :
    v=0 := by
  let w := a*(b*c)
  let d := a+(b+c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  have he (i : ℕ) (hi : i<r*d) : value v (f i)=0 := by
    refine Eq.trans ?_ (congrFun hv ⟨i,hi⟩)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeff,Matrix.map_apply,jac,f,apply_ite,map_one,map_zero]
  simp only [selected,geo_eq _ _ hw,Bool.and_eq_true,decide_eq_true_eq,grouped] at hc
  obtain ⟨⟨hs,hm⟩,hc⟩ := hc
  have hl := Nat.mul_le_mul_right d hs
  let g := fun i => f (((cols >>> (24*i))%16777216)%(r*d))
  have gl : ∀ i,g i<base w := fun i => row_lt a b c P _
  have hq : ∀ l : Fin w,q.testBit l.val=true → v l=0 :=
    mark_sound v f _ _ _ (fun j _ u => he j (by omega))
  have hm' (i : ℕ) (hi : i<k*len) : word w (line w (k*len)) i * keep w q < base w := by
    rw [w_line _ _ _ hw hi,one_mul]
    simp only [keep,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  funext l
  change v l=0
  cases hk : q.testBit l.val with
  | true => exact hq l hk
  | false =>
    refine sweep_sound v hw (k*len) (k*len) _ op q le_rfl ?_ hc l hk
    intro i hi
    have hi' : i<k*len := hi
    rw [w_and,w_mul _ _ _ _ hm' i hi',w_line _ _ _ hw hi',one_mul,
        row_at _ g gl _ _ _ hi',zero_add]
    exact kept v q _ hq (he _ (Nat.mod_lt _ hm))

abbrev State := ℕ × ℕ × ℕ

def advance (w mask : ℕ) : ℕ → State → Option State
  | 0, z => some z
  | n+1, (x,ops,used) =>
    let j := ops % 16777216
    if j < w then
      if (word w x 0).testBit j then
        advance w mask n (clean w mask x j >>> w,ops >>> 24,used ||| (1 <<< j))
      else none
    else advance w mask n (x >>> w,ops >>> 24,used)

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
    by_cases hj : op % 16777216 < w
    · simp only [hj,↓reduceIte] at h ⊢
      split at h
      next hp =>
        apply Bool.and_eq_true_iff.mpr
        exact ⟨hp,ih _ h⟩
      next => contradiction
    · simp only [hj,↓reduceIte] at h ⊢
      exact ih _ h

def start (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ) : State :=
  let d := a+(b+c)
  let w := a*(b*c)
  let f := row a b c P
  let q := mark f (r*d-s*d) (s*d) t
  let mask := geometric w (k*len)
  let g := fun i => f (((cols >>> (24*i))%16777216)%(r*d))
  (groupRows w len g k 0 &&& (mask * keep w q),op,q)

theorem select (a b c r : ℕ) (P : Array Point) (s t k cols len op : ℕ)
    (hs : s≤r ∧ 0<r*(a+(b+c)))
    (h : pass (a*(b*c)) (geometric (a*(b*c)) (k*len)) (k*len)
      (start a b c r P s t k cols len op)=true) :
    selected a b c r P s t k cols len op=true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs,h⟩

end Friedland.Binary.Wide
end
