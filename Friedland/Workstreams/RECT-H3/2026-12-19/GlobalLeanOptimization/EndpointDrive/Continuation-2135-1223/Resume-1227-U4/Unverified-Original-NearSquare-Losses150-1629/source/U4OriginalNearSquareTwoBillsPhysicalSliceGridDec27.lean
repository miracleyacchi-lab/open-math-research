import U4OriginalNearSquareTwoPhysicalPrefixesDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46
namespace RectangularH3.V24Central
set_option maxHeartbeats 2000000

lemma shiftLaw {p n : ℕ} (hn : 1≤n) (hp : n≤p ∧ p≤n+1) :
    p*(p-1) = n*(n-1)+2*(n*(p-n)) := by
  rcases (show p=n ∨ p=n+1 by omega) with e|e
  · simp [e]
  rw [e,show n+1-n=1 by omega,show n+1-1=n by omega]
  nlinarith only [congrArg (fun z : ℕ=>n*z) (Nat.sub_add_cancel hn)]

lemma sendBills {a b r n d u k p j q x y : ℕ}
    (ha : 2≤a) (ab : a≤b) (hn : 1≤n) (ka : k<a)
    (hk : n≤k ∧ k≤n+1) (hp : n≤p ∧ p≤n+1)
    (l : a*b≤r+L a b*n+2*u)
    (h : a*b+2*d≤r+L a b*(n+1)+2*u)
    (flow : q+u≤j+d*(k-n))
    (e : x+j+n*(k-n)=d+n-1) (z : y+q+n*(p-n)=d+n-1) :
    (a-k)*(b-k) ≤ r-k+(p*(p-1)-2*x)+2*y := by
  have pr : a*b+2*(d*(k-n))≤r+L a b*k+2*u := by
    rcases (show k=n ∨ k=n+1 by omega) with v|v
    · simpa [v] using l
    simpa [v] using h
  have price : a*b+k*(k-1)+2*x ≤ r+L a b*k+p*(p-1)+2*y := by
    rw [shiftLaw hn hk,shiftLaw hn hp]
    omega
  have len : L a b+2=a+b := by unfold L;omega
  have bill : (a-k)*(b-k)+L a b*k+k=a*b+k*(k-1) := by
    zify [show k≤a by omega,show k≤b by omega,show 1≤k by omega] at len ⊢
    linarith only [congrArg (fun w:ℤ => w*k) len]
  omega

/-- V24 §6.120, with two recipients per original slice.
Both neighbouring point counts may differ by one. -/
def Slice (a b c r d p : ℕ) : Prop :=
  let n := r/c
  let u := d*(r%c)/c
  3≤c ∧ a≤b ∧ 1≤n ∧ 1≤d ∧ p≤n ∧ 2*(n+1)+p≤a ∧
    2*(d+n-1)≤p*(p-1) ∧ a*b≤r+L a b*n+2*u ∧ a*b+2*d≤r+L a b*(n+1)+2*u

theorem sliceGrid {a b c r d p : ℕ} (cert : Slice a b c r d p) : GridSpan a b c r := by
  let n := r/c
  let u := d*(r%c)/c
  obtain ⟨hc,ab,hn,hd,sub,room,cap,small,large⟩ := cert
  let _ : NeZero c := ⟨by omega⟩
  have cp : 0<c := by omega
  let A := finRotate c
  let K := balancedOwner100 c r
  let F (i : Fin c) := d*(i.val*r%c)/c
  let x (i : Fin c) := d+n-1-(F (A i)+n*(K i-n))
  have k (i : Fin c) : n≤K i ∧ K i≤n+1 := balanced_owner_bounds100 cp i
  have f (i : Fin c) : F i < d := by
    unfold F
    rw [Nat.div_lt_iff_lt_mul cp]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ cp) hd
  have e (i : Fin c) : x i+F (A i)+n*(K i-n)=d+n-1 := by
    have := f (A i)
    have h := k i
    have h1 := Nat.mul_le_mul_left n (show K i-n≤1 by omega)
    unfold x
    omega
  refine grid_of_two_prefixes (Fintype.card_fin c) K
    (balanced_owner_total100 cp) ab (fun i => by have := k i;omega)
    A.symm A x (fun q => separate hc q) p (fun i => sub.trans (k i).1) ?_ ?_ ?_
  · intro i
    have ei := e i
    omega
  · intro i
    have := k i
    have := k (A.symm i)
    omega
  · intro i
    have z := e (A.symm i)
    rw [A.apply_symm_apply] at z
    exact sendBills (by omega) ab hn (by have := k i;omega) (k i) (k (A.symm i)) small large
      (priceStep (d:=d) (r:=r) cp i) (e i) z
#print axioms sliceGrid
end RectangularH3.V24Central
