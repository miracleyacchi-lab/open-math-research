import U5V24AuthenticAbbreviationAttributesFor562OriginalValuesDec27
import U1EveryNativeTwoReceiverFlow
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000

/-- The carry in successive fractional parts is exactly the extra point
of the corresponding slice. -/
lemma rulerStep {c r : ℕ} (cp : 0<c) (i : Fin c) :
    let n := r/c
    let K := balancedOwner100 c r i
    ((i.val+1)*r)%c + c*(K-n) = i.val*r%c + r%c := by
  intro n K
  have a := Nat.div_add_mod (i.val*r) c
  have b := Nat.div_add_mod ((i.val+1)*r) c
  have d := Nat.div_add_mod r c
  have hi : i.val*r/c ≤ (i.val+1)*r/c := Nat.div_le_div_right (Nat.mul_le_mul_right r (show i.val ≤ i.val+1 by omega))
  have hm : n≤K := (balanced_owner_bounds100 cp i).1
  have hk : K+i.val*r/c=(i.val+1)*r/c := Nat.sub_add_cancel hi
  have z := congrArg (fun w:ℕ => c*w) hk
  rw [Nat.mul_add] at z
  rw [Nat.mul_sub]
  have x : (i.val+1)*r=i.val*r+r := Nat.succ_mul _ _
  have sm := Nat.mul_le_mul_left c hm
  unfold n at *
  omega

/-- A floor estimate on adjacent weights. This allows an integer share to
be used at each slice even when the numerator does not divide c. -/
lemma priceStep {c r d : ℕ} [NeZero c] (cp : 0<c) (i : Fin c) :
    let K := balancedOwner100 c r i
    let F (j : Fin c) := d*(j.val*r%c)/c
    F i + d*(r%c)/c ≤ F (finRotate c i)+d*(K-r/c) := by
  intro K F
  have iv : Fin.ofNat c i.val=i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  have nv : finRotate c i = Fin.ofNat c (i.val+1) := by
    rw [←original_ruler_rotate_fin738,iv]
  have ie : ((finRotate c i).val*r)%c=((i.val+1)*r)%c := by
    rw [nv]
    exact Nat.mod_mul_mod _ _ _
  have eq := congrArg (fun z : ℕ => d*z) (rulerStep (r:=r) cp i)
  change d*(((i.val+1)*r)%c+c*(K-r/c))=d*(i.val*r%c+r%c) at eq
  unfold F
  rw [ie]
  have b := Nat.div_mul_le_self (d*(i.val*r%c)) c
  have a := Nat.div_mul_le_self (d*(r%c)) c
  have h : d*(((i.val+1)*r)%c) < (d*(((i.val+1)*r)%c)/c+1)*c :=
    (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a:=c)
  nlinarith only [eq,b,a,h]

lemma separate {c : ℕ} [NeZero c] (hc : 3≤c) (q : Fin c) :
    let A := finRotate c
    A.symm q ≠ q ∧ A.symm (A.symm q) ≠ q ∧ A.symm q ≠ A.symm (A.symm q) := by
  intro A
  have step (i : Fin c) : (A i).val = i.val+1 ∨ (A i).val+c=i.val+1 := by
    have x : Fin.ofNat c i.val=i := by apply Fin.ext;exact Nat.mod_eq_of_lt i.isLt
    have y : A i=Fin.ofNat c (i.val+1) := by rw [←original_ruler_rotate_fin738,x]
    rw [y]
    change (i.val+1)%c = _ ∨ (i.val+1)%c+c = _
    by_cases e : i.val+1<c
    · exact .inl (Nat.mod_eq_of_lt e)
    rw [show i.val+1=c by omega,Nat.mod_self]
    omega
  have one := step (A.symm q)
  have two := step (A.symm (A.symm q))
  rw [A.apply_symm_apply] at one two
  omega
#check @rulerStep
#print axioms rulerStep
#check @priceStep
#print axioms priceStep
#check @separate
#print axioms separate
end RectangularH3.V24Central
