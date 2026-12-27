import U4OriginalNearSquareTwoPhysicalPrefixesDec27
import U4OriginalNearSquareRoundedSlicesDec27
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.V24Central
set_option maxHeartbeats 2200000

def tri (n : ℕ) := n*(n-1)/2

lemma tri_twice (n : ℕ) : 2 * tri n = n*(n-1) := by
  have e := Finset.sum_range_id_mul_two n
  rw [Finset.sum_range_id] at e
  exact (Nat.mul_comm _ _).trans e

lemma billParity {a b k v r x y E f g w : ℕ} (_ha : 2≤a) (ab : a≤b)
    (ka : k<a) (kp : 1≤k) (vol : a*b≤r+E) (pay : E+2*f≤L a b*k+2*g)
    (s : x+tri k+g=w) (t : y+tri v+f=w) :
    (a-k)*(b-k)≤r-k+(v*(v-1)-2*x)+2*y := by
  have len : L a b+2=a+b := by unfold L;omega
  have e : (a-k)*(b-k)+L a b*k+k=a*b+k*(k-1) := by
    zify [show k≤a by omega,show k≤b by omega,kp] at len ⊢
    linarith only [congrArg (fun w:ℤ => w*k) len]
  have := tri_twice k
  have := tri_twice v
  omega

/-- Numerical sufficient condition with no quantification over slices. -/
def Parity (a b c r E lo hi p : ℕ) : Prop :=
  let l := L a b
  3≤c ∧ 2≤a ∧ a≤b ∧ 1≤p ∧ p≤lo ∧ 2*hi+p≤a ∧
  a*b≤r+E ∧ c*E≤r*l ∧ (l%2=1 ∨ E%2=0) ∧
  (lo+1)*l≤E ∧ E+2*l+(r*l-c*E)≤(hi+1)*l ∧
  hi*(hi-1)+2*l≤p*(p-1)+lo*(lo-1)

theorem parityGrid {a b c r E lo hi p : ℕ} (h : Parity a b c r E lo hi p) : GridSpan a b c r := by
  obtain ⟨hc,ha,ab,pp,pl,room,vol,rank,par,bot,top,cap⟩ := h
  have lp : 0<L a b := by unfold L;omega
  let _ : NeZero c := ⟨by omega⟩
  obtain ⟨K,F,mark,ok⟩ := roundedSlices hc lp par rank bot top
  let A := finRotate c
  let w := tri hi+L a b
  let x (i : Fin c) := w-(tri (K i)+F (A i))
  have bound (i : Fin c) : lo*(lo-1)≤K i*(K i-1) ∧ K i*(K i-1)≤hi*(hi-1) := by
    obtain ⟨le,ge,_⟩ := ok i
    exact ⟨Nat.mul_le_mul le (Nat.sub_le_sub_right le _),Nat.mul_le_mul ge (Nat.sub_le_sub_right ge _)⟩
  have ex (i : Fin c) : x i+tri (K i)+F (A i)=w := by
    have := (bound i).2
    have := (ok (A i)).2.2.1
    unfold x w tri
    omega
  refine grid_of_two_prefixes (Fintype.card_fin c) K mark ab
    (fun i => by have := (ok i).2.1;omega) A.symm A x (fun q => separate hc q) p
    (fun q => pl.trans (ok q).1) ?_ ?_ ?_
  · intro i
    have e := ex i
    have := tri_twice (K i)
    have := tri_twice hi
    have := (bound i).1
    unfold w at e
    omega
  · intro i
    have := (ok i).2.1
    have := (ok (A.symm i)).2.1
    omega
  · intro i
    have y := ex (A.symm i)
    rw [A.apply_symm_apply] at y
    obtain ⟨l,u,_,z⟩ := ok i
    exact billParity ha ab (by omega) (by omega) vol z (ex i) y
#print axioms parityGrid
end RectangularH3.V24Central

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
