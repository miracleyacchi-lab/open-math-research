import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 5000000
variable {a b r:ℕ}

def next59 (i:Fin a) : Fin a:=⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
def prev59 (i:Fin a) : Fin a:=⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
theorem cycle59 (ha:3≤a) (i:Fin a) :
    prev59 (next59 i)=i ∧ next59 (prev59 i)=i ∧
    prev59 i≠i ∧ next59 i≠i ∧ next59 i≠prev59 i:=by
  simp only [←Fin.val_inj,ne_eq,next59,prev59]
  split_ifs <;> first | contradiction | omega

def dist59 (a r i:ℕ):ℕ:=(i+1)*r/a-i*r/a
def count59 (r:ℕ) (i:Fin a):ℕ:=dist59 a r i.val
def shared59 (b r:ℕ) (i:Fin a):ℕ:=count59 r i+count59 r (next59 i)-b
def spare59 (b r:ℕ) (i:Fin a):ℕ:=count59 r i-(shared59 b r i+shared59 b r (prev59 i))

theorem step59 (a r i:ℕ):i*r/a+dist59 a r i=(i+1)*r/a:=by
  have t: i*r/a≤(i+1)*r/a:=Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ i))
  exact Nat.add_sub_of_le t

theorem periodic59 (ha:0<a) (r i:ℕ) :
    dist59 a r (i+a)=dist59 a r i:=by
  unfold dist59
  rw [show i+a+1=i+1+a by omega, Nat.add_mul (i+1) a,Nat.add_mul i a,
    Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ ha]
  omega

theorem counts59 (ha:0<a) (r:ℕ) :
    (∑i:Fin a,count59 r i)=r:=by
  have s (n:ℕ):(∑i:Fin n,dist59 a r i.val)=n*r/a:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih]
      exact step59 a r n
  exact (s a).trans (Nat.mul_div_cancel_left r ha)

theorem pair59 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (i:Fin a) :
    b≤count59 r i + count59 r (next59 i) ∧
    count59 r i + count59 r (next59 i) + count59 r (next59 (next59 i))≤2*b:=by
  have hp:0<a:=by omega
  have n1 (j:Fin a):count59 r (next59 j)=dist59 a r (j.val+1):=by
    unfold count59 next59
    dsimp only
    split
    · rfl
    rename_i h
    rw [show j.val+1=0+a by omega,periodic59 hp]
  have n2:count59 r (next59 (next59 i))=dist59 a r (i.val+2):=by
    rw [n1]
    unfold next59
    dsimp only
    split
    · rfl
    rename_i h
    rw [show i.val+2=(0+1)+a by omega,periodic59 hp]
  rw [n2,n1]
  change b≤dist59 a r i.val+_ ∧ dist59 a r i.val+_+_≤_
  have p:=step59 a r i.val
  have q:=step59 a r (i.val+1)
  have s:=step59 a r (i.val+2)
  have left:=Nat.div_le_div_right (c:=a) (Nat.add_le_add_left lo (i.val*r))
  have right:=Nat.div_le_div_right (c:=a) (Nat.add_le_add_left up (i.val*r))
  rw [Nat.add_mul_div_left _ _ hp,←Nat.add_mul] at left
  rw [Nat.add_mul_div_left _ _ hp,←Nat.add_mul] at right
  rw [show i.val+1+1=i.val+2 by omega] at q
  rw [show i.val+2+1=i.val+3 by omega] at s
  omega

theorem sizes59 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (i:Fin a) :
    shared59 b r i+shared59 b r (prev59 i)+spare59 b r i=count59 r i ∧
    shared59 b r i+shared59 b r (prev59 i)+spare59 b r i+
      shared59 b r (next59 i)+spare59 b r (next59 i)=b:=by
  have fits (j:Fin a):shared59 b r j+shared59 b r (prev59 j)+spare59 b r j=count59 r j:=by
    have x:=pair59 ha lo up (prev59 j)
    rw [(cycle59 ha j).2.1] at x
    have y:=(pair59 ha lo up j).1
    unfold spare59 shared59
    rw [(cycle59 ha j).2.1]
    omega
  have n:=fits (next59 i)
  rw [(cycle59 ha i).1] at n
  have y:=(pair59 ha lo up i).1
  have d:shared59 b r i+b=count59 r i+count59 r (next59 i):=Nat.sub_add_cancel y
  exact ⟨fits i,by have :=fits i;omega⟩
#print axioms cycle59
#print axioms sizes59
#print axioms counts59
end RectangularH3.U2Jan
