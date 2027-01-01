import U2G148
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}

abbrev F:=ZMod 2
def bit (x:Bool):F:=if x then 1 else 0
@[simp] theorem bf:bit false=0:=rfl
@[simp] theorem bt:bit true=1:=rfl
theorem xor149 (x y:Bool):bit (x ^^ y)=bit x+bit y:=by
  cases x <;>cases y <;>decide +kernel
theorem and149 (x y:Bool):bit (x && y)=bit x*bit y:=by
  cases x <;>cases y <;>decide +kernel

def dot (f:Fin w→F) (z i:Nat):F:=∑j:Fin w,bit (rc w z i j.val)*f j

theorem step149 (f:Fin w→F) (hi:i<m) (p q:Nat) (h:dot f z q=0):
    dot f (step m w z p q) i=dot f z i:=by
  have proof (j:Fin w):bit (rc w (step m w z p q) i j.val)*f j=
      bit (rc w z i j.val)*f j+bit (rc w z i p)*(bit (rc w z q j.val)*f j):=by
    rw [entry147 hi j.isLt,xor149,and149,add_mul,mul_assoc]
  unfold dot at *
  rw [Finset.sum_congr rfl (fun j _=>proof j),Finset.sum_add_distrib,
    ←Finset.mul_sum,h,mul_zero,add_zero]

theorem run149 (f:Fin w→F) (hh:0<h) (hn:∀j,j<h→dot f z j=0)
    (seed n:Nat) (hi:i<h+w):
    dot f (run h w seed n z) i=dot f z i:=by
  induction n generalizing z with
  | zero=>rfl
  | succ l ih=>
    rw [run]
    let e:=row 32 l seed
    have prev:=hn (e/w%h) (Nat.mod_lt _ hh)
    exact (ih (fun j hj=>(step149 f (show j<h+w by omega) (e%w) _ prev).trans (hn j hj))).trans
      (step149 f hi _ _ prev)

theorem aug149 (f:Fin w→F) (i:Fin w) (h z:Nat):
    dot f (aug h w z) (h+i.val)=f i:=by
  unfold dot
  have p (j:Fin w):bit (rc w (aug h w z) (h+i.val) j.val)*f j=(if j=i then f j else 0):=by
    rw [aug_high i.isLt j.isLt]
    by_cases e:j=i
    · simp [e]
    simp [e,show i.val≠j.val from fun w=>e (Fin.ext w.symm)]
  rw [Finset.sum_congr rfl (fun j _=>p j),Finset.sum_ite_eq' _ i,if_pos (Finset.mem_univ i)]

theorem solved149 (f:Fin w→F) (hh:0<h) (hn:∀j,j<h→dot f z j=0)
    (seed n:Nat) (i:Fin w):dot f (solve h w z seed n) i.val=f i:=by
  have base:∀j,j<h→dot f (aug h w z) j=0:=by
    intro j hj
    rw [←hn j hj]
    refine Finset.sum_congr rfl (fun k _=>?_)
    rw [aug_low hj k.isLt]
  have end0:=run149 f hh base seed n (i:=h+i.val) (by omega)
  rw [aug149] at end0
  refine Eq.trans ?_ end0
  refine Finset.sum_congr rfl (fun k _=>?_)
  simp only [rc,solve,Nat.testBit_shiftRight,Nat.add_mul,Nat.add_assoc]

theorem direct149 (f:Fin w→F) (hh:0<h) (hn:∀j,j<h→dot f z j=0)
    (ok:solve h w z q n=0) (i:Fin w):f i=0:=by
  rw [←solved149 f hh hn q n i,ok]
  simp [dot,rc]

theorem sumXX149 (f:Nat→Nat) (n k:Nat):
    bit ((xx f n).testBit k)=∑i:Fin n,bit ((f i.val).testBit k):=by
  induction n with
  | zero=>simp [xx]
  | succ n ih=>
    rw [xx,Nat.testBit_xor,xor149,ih,Fin.sum_univ_castSucc]
    rfl

#print axioms direct149
end RectangularH3.U2Jan.Binary
