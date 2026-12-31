import SmallWMod
import M2PairOfTruePeriodGrids6592135V2
/-! Packed-digit arithmetic over ZMod 251.  Copied verbatim (namespace changed)
from Digits1251 / Mask1252 / Fast1253 / Inverse1254 (checkRow, readRow) of the U2
package, so that it can be used in the main-profile environment. -/
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000
namespace RectangularH3.ClaudeGale
noncomputable section
def base:ℕ:=2^32
def sheet (n d:ℕ):ℕ:=Nat.rec 0 (fun _ z=>d+base*z) n
def digit (i x:ℕ):ℕ:=x/base^i%base
theorem bp:0<base:=by decide +kernel

theorem low (i n d x:ℕ) (h:d<base) : digit i (x &&& sheet n d)≤d:=by
  induction i generalizing n x with
  | zero=>
    cases n with
    | zero=>simp [digit,sheet]
    | succ n=>
      change digit 0 (x &&& (d+base*sheet n d))≤d
      have t:(d+base*sheet n d)%base=d:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      unfold digit
      rw [pow_zero,Nat.div_one,(show ∀x y:ℕ,(x &&& y)%base=x%base &&& y%base from fun _ _=>Nat.and_mod_two_pow),t]
      exact Nat.and_le_right
  | succ i ih=>
    cases n with
    | zero=>simp [digit,sheet]
    | succ n=>
      change digit (i+1) (x &&& (d+base*sheet n d))≤d
      have t:(d+base*sheet n d)/base=sheet n d:=by
        rw [Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt h,zero_add]
      unfold digit
      rw [pow_succ',←Nat.div_div_eq_div_mul,(show ∀x y:ℕ,(x &&& y)/base=x/base &&& y/base from fun _ _=>Nat.and_div_two_pow),t]
      exact ih _ _

theorem readDigit {I:Type} [Fintype I] (a z:I→ℕ) (d:ℕ)
    (bd:∀ i j,digit i (z j)≤d) (sum:(∑j,a j)*d<base) (i:ℕ):
    digit i (∑j,a j*z j)=∑j,a j*digit i (z j):=by
  have spec (t:ℕ) :
      (∑j,a j*(z j/base^t))/base=(∑j,a j*(z j/base^(t+1))) ∧
      (∑j,a j*(z j/base^t))%base=∑j,a j*digit t (z j):=by
    apply (Nat.div_mod_unique bp).mpr
    constructor
    · rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      unfold digit
      rw [mul_left_comm base,←mul_add,add_comm, Nat.div_add_mod]
    have z' := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>Nat.mul_le_mul_left (a j) (bd t j))
    rw [←Finset.sum_mul] at z'
    exact z'.trans_lt sum
  have hi:(∑j,a j*z j)/base^i=(∑j,a j*(z j/base^i)):=by
    induction i with
    | zero=>simp
    | succ i ih=>rw [pow_succ,←Nat.div_div_eq_div_mul,ih];exact (spec i).1
  unfold digit
  rw [hi];exact (spec i).2

theorem unitDigit (i j:ℕ):digit j (base^i)=if i=j then 1 else 0:=by
  unfold digit
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide +kernel : 1<base) h),
      Nat.zero_mod,if_neg h.ne]
  · rw [if_pos rfl,Nat.div_self (pow_pos bp _),Nat.mod_eq_of_lt (by decide +kernel : 1<base)]
  obtain ⟨t,eq⟩:=Nat.exists_eq_add_of_lt h
  rw [if_neg h.ne',eq,add_assoc,pow_add,Nat.mul_div_cancel_left _ (pow_pos bp _),pow_succ',Nat.mul_mod_right]

theorem addDigit (i u v:ℕ) (h:∀j,digit j u+digit j v<base) :
    digit i (u+v)=digit i u+digit i v:=by
  have spec (t:ℕ):
      (u/base^t+v/base^t)/base=u/base^(t+1)+v/base^(t+1) ∧
      (u/base^t+v/base^t)%base=digit t u+digit t v:=by
    apply (Nat.div_mod_unique bp).mpr
    refine ⟨?_,h _⟩
    unfold digit
    rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,mul_add]
    have p:=Nat.div_add_mod (u/base^t) base
    have q:=Nat.div_add_mod (v/base^t) base
    omega
  have hi:(u+v)/base^i=u/base^i+v/base^i:=by
    induction i with
    | zero=>simp
    | succ i ih=>rw [pow_succ,←Nat.div_div_eq_div_mul,ih];exact (spec i).1
  unfold digit
  rw [hi];exact (spec i).2
abbrev p:ℕ:=251
instance factP:Fact (Nat.Prime p):=⟨by decide +kernel⟩
abbrev F:=ZMod p

def clip (m x:ℕ):ℕ:= x &&& sheet m 255
def eqPacked (m i s:ℕ):Bool:=
  let e:=base^i
  let z:=(s-e)/p &&& sheet m 16777215
  decide (s=e+p*z)

theorem timesDigit (m x i:ℕ) :
    digit i (p*(x &&& sheet m 16777215))=p*digit i (x &&& sheet m 16777215):=by
  simpa using readDigit (I:=Unit) (fun _=>p) (fun _=>x &&& sheet m 16777215)
    16777215 (fun j _=>low j m 16777215 x (by decide +kernel)) (by simp;decide +kernel) i

theorem eqSound (m i s j:ℕ) (ok:eqPacked m i s=true):
    (digit j s:F)=if i=j then 1 else 0:=by
  let x:=(s-base^i)/p
  let z:=x &&& sheet m 16777215
  have h:s=base^i+p*z:=of_decide_eq_true ok
  have bd (t:ℕ):digit t (base^i)+digit t (p*z)<base:=by
    unfold z
    rw [unitDigit,timesDigit]
    have le:=low t m 16777215 x (by decide +kernel)
    unfold p base
    split <;> omega
  rw [h,addDigit _ _ _ bd,unitDigit]
  unfold z
  rw [timesDigit,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  split <;> simp

theorem sound {I:Type} [Fintype I] (a z:I→ℕ) (m i j:ℕ)
    (sum:(∑t,a t)*255<base)
    (ok:eqPacked m i (∑t,a t*clip m (z t))=true) :
    (∑t,(a t:F)*(digit j (clip m (z t)):F))=if i=j then 1 else 0:=by
  have q:=eqSound _ _ _ j ok
  rw [readDigit a (fun t=>clip m (z t)) 255
    (fun u t=>low u m _ (z t) (by decide +kernel)) sum j,Nat.cast_sum] at q
  simpa only [Nat.cast_mul] using q


def fs (n:ℕ) (f:Fin n→ℕ):ℕ:=
  Nat.rec (motive:=fun t=>(Fin t→ℕ)→ℕ) (fun _=>0)
    (fun t prev z=>prev (fun i=>z i.castSucc)+z (Fin.last t)) n f
def fa (n:ℕ) (f:Fin n→Bool):Bool:=
  Nat.rec (motive:=fun t=>(Fin t→Bool)→Bool) (fun _=>true)
    (fun t prev z=>prev (fun i=>z i.castSucc) && z (Fin.last t)) n f

class Fast (I:Type) [Fintype I] where
  size:ℕ
  code:I→ℕ
  small:∀ i,code i<size
  inj:Function.Injective code
  plus:(I→ℕ)→ℕ
  every:(I→Bool)→Bool
  add:∀ f,plus f=∑i,f i
  yes:∀ f,every f=true→∀i,f i=true

open Fast
instance fFin (n:ℕ):Fast (Fin n) where
  size:=n
  code:=Fin.val
  small:=Fin.isLt
  inj:=Fin.val_injective
  plus:=fs n
  every:=fa n
  add:=by
    intro f
    induction n with
    | zero=>simp [fs]
    | succ n ih=>
      change fs n (fun i=>f i.castSucc)+f (Fin.last n)=_
      rw [ih,Fin.sum_univ_castSucc]
  yes:=by
    intro f h
    induction n with
    | zero=>exact fun i=>Fin.elim0 i
    | succ n ih=>
      change (fa n (fun i=>f i.castSucc) && f (Fin.last n))=true at h
      obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
      exact Fin.lastCases (motive:=fun i=>f i=true) h2 (ih _ h1)

variable {I U:Type} [Fintype I] [Fast I] [Fintype U] [Fast U]
def lenF (I:Type) [Fintype I] [Fast I]:ℕ:=Fast.size (I:=I)
instance fSum :Fast (I⊕U) where
  size:=lenF I+lenF U
  code:=Sum.elim code (fun j=>lenF I+code j)
  small:=by
    rintro (i|j)
    · exact (small i).trans_le (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (small j) _
  inj:=by
    rintro (i|j) (k|l) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (inj h)
    · exact ((small i).not_ge (h.ge.trans' (Nat.le_add_right _ _))).elim
    · exact ((small k).not_ge (h.le.trans' (Nat.le_add_right _ _))).elim
    exact congrArg Sum.inr (inj (Nat.add_left_cancel h))
  plus:=fun f=>plus (fun i=>f (.inl i))+plus (fun j=>f (.inr j))
  every:=fun f=>every (fun i=>f (.inl i)) && every (fun j=>f (.inr j))
  add:=by intro f;rw [Fast.add,Fast.add,Fintype.sum_sum_type]
  yes:=by
    intro f h
    obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
    rintro (i|j)
    · exact yes _ h1 i
    exact yes _ h2 j

theorem mixInj {x y u v n:ℕ} (ux:u<n) (vy:v<n) (e:x*n+u=y*n+v):x=y ∧ u=v:=by
  have h:x=y:=by
    rcases lt_trichotomy x y with h|rfl|h
    · have b:=Nat.mul_le_mul_right n (show x+1≤y from h)
      rw [Nat.add_mul,one_mul] at b
      omega
    · rfl
    have b:=Nat.mul_le_mul_right n (show y+1≤x from h)
    rw [Nat.add_mul,one_mul] at b
    omega
  rw [h] at e
  exact ⟨h,Nat.add_left_cancel e⟩

instance fProd :Fast (I×U) where
  size:=lenF I*lenF U
  code:=fun p=>code p.1*lenF U + code p.2
  small:=by
    intro p
    have h:=Nat.mul_le_mul_right (lenF U) (small p.1)
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left (small p.2) _) h
  inj:=by
    intro x y e
    obtain ⟨h1,h2⟩:=mixInj (small x.2) (small y.2) e
    exact Prod.ext (inj h1) (inj h2)
  plus:=fun f=>plus (fun i=>plus (fun j=>f (i,j)))
  every:=fun f=>every (fun i=>every (fun j=>f (i,j)))
  add:=by intro f;simp only [Fast.add,Fintype.sum_prod_type]
  yes:=by intro f h p;exact yes _ (yes _ h p.1) p.2
open Fast
section
variable {V:Type} [Fintype V] [Fast V]
def checkRow (m i:ℕ) (a z:V→ℕ):Bool:=
  decide (plus a*255<base) && eqPacked m i (plus (fun t=>a t*clip m (z t)))

theorem readRow (m i j:ℕ) (a z:V→ℕ) (ok:checkRow m i a z=true):
    (∑t,(a t:F)*(digit j (clip m (z t)):F))=if i=j then 1 else 0:=by
  unfold checkRow at ok
  simp only [Fast.add,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact sound _ _ _ _ _ ok.1 ok.2
end
#print axioms readRow
end
end RectangularH3.ClaudeGale
