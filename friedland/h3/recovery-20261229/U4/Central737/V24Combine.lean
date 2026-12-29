import V24Receiver
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46
namespace RectangularH3.V24Central
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

/-- Conservative specialization of X.3. Bounds only, with no per-receiver witnesses. -/
def Cert (a b c r t m D sig A S g w v : ℕ) : Prop :=
  25 ≤ a ∧ 0 < b ∧ a+b-2+t=c ∧ r/a=m ∧ 2*m=b+D ∧
  sig=r*(a+b-2+c)-a*b*c ∧ sig/a+1≤S ∧
  (a-1)*(2*b+t+a-4)+4*a < a*(A+1) ∧
  (D+2 < b-(m+1) ∨ 6*r+3*a < 4*a*b) ∧ b+D+2 ≤ c ∧ g+4 ≤ D ∧
  2*(D+2)+g ≤ m+w ∧ a*w < D ∧ (A+(if w=0 then 0 else D-1))/D ≤ g ∧
  (a-3)*(b-m)+(D+2) ≤ v ∧
  m+1+(g+1)*(c-b-D) ≤ v ∧
  (D+2)-1+g*(b-m-D-1)+(b-m-1) ≤ v ∧
  v+(m+1)+g+1+S+b+(D+2) ≤ r

theorem supply {a b c r t m D sig A S g w v : ℕ}
    (hr : expected a b c = r) (cert : Cert a b c r t m D sig A S g w v) :
    rosterFull75ActualHit1353 a b c := by
  obtain ⟨ha,hb,hc,hm,hd,hs,hS,hA,cap,small,gstep,room,few,quot,bulk,extra,long,cash⟩ := cert
  let _ : NeZero a := ⟨by omega⟩
  have pa : 0<a := by omega
  have lim : 3*D+3<b := by
    rcases cap with h|h
    · omega
    have ht : m*a≤r := hm ▸ Nat.div_mul_le_self r a
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    nlinarith only [ht,h,congrArg (fun x:ℕ=>x*a) hd]
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let G := N.trans N
  let K (i : Fin a) := b-M i
  let sg := balancedOwner100 a sig
  have mb (i : Fin a) : m ≤ M i ∧ M i ≤ m+1 := hm ▸ balanced_owner_bounds100 (R:=r) pa i
  have sb (i : Fin a) : sg i ≤ S := (balanced_owner_bounds100 (R:=sig) pa i).2.trans hS
  have dd (i : Fin a) : D ≤ d i ∧ d i ≤ D+2 := by
    change D ≤ M i + M (N i) - b ∧ M i + M (N i) - b ≤ D+2
    have := mb i
    have := mb (N i)
    omega
  have kb (i : Fin a) : 0<K i ∧ K i ≤ b-m ∧ m ≤ K i + D + 1 := by
    have := mb i
    unfold K
    omega
  obtain ⟨base,bd,fl⟩ := fluxBox (A:=A) (by omega) hb hc hr hs (by omega) (by omega) hA (by omega) (by omega)
  obtain ⟨z,_,off⟩ := offset d base (fun i => (dd i).1) (fun i => (dd i).2) (by omega) bd room few quot
  let y (i : Fin a) := base i+z
  let q (i : Fin a) := y i / d i
  let rem (i : Fin a) := y i % d i
  let e (i : Fin a) := if rem i = 0 then 0 else 1
  let p (i : Fin a) := M i - q i - e i
  have qb (i : Fin a) : q i ≤ g := (off i).1
  let del (u : Fin a) :=
    let i := G.symm u
    let j := N.symm i
    r - M u - M (N.symm u) - p i - e i - q j - e j - sg u
  apply actual_two_rotations_into_original_full75_hit1452 ha
  unfold NativeFixedFull75Ledger1451
  rw [hr]
  refine ⟨y,del,sg,?_,?_⟩
  · intro i
    have di := dd i
    have h₁ := kb (G i)
    have h₃ := mb i
    have eq := qb i
    have el : e i ≤ 1 := by unfold e;split <;> omega
    have pp : K (G i)+3 ≤ p i := by unfold p;omega
    have limits : d i<K (G i) ∧ d i<K (N (G i)) := by
      rcases cap with h|h
      · have := mb (G i)
        have := mb (N (G i))
        unfold K
        omega
      exact ⟨true_original_next_two_cyclic_K854 a b r i h (show 0<d i by omega),
        true_original_skipped_cyclic_owner854 a b r i h (show 0<d i by omega)⟩
    refine ⟨show 2 ≤ d i by omega,limits.1,limits.2,pp,?_⟩
    change 0<rem i → 2*d i-rem i ≤ p i
    intro r0
    have h₄ : rem i = 0 ∨ 2*d i + g + 1 ≤ m+rem i := (off i).2
    unfold p
    omega
  · intro u
    let i := G.symm u
    let j := N.symm i
    have gi : N (N i) = u := G.apply_symm_apply u
    have ni : N i = N.symm u := N.eq_symm_apply.mpr gi
    have nj : N j = i := N.apply_symm_apply i
    have du := dd (N.symm u)
    have mu := mb u
    have mp := mb (N.symm u)
    have ku := kb u
    have eq : b+d (N.symm u) = M (N.symm u)+M u := by
      change b+(M (N.symm u)+M (N (N.symm u))-b) = _
      rw [N.apply_symm_apply]
      omega
    have mlim : M (N.symm u)+M u ≤ c := by omega
    have dk : d j + K u ≤ M j+1 := by
      change M j + M (N j) - b + (b-M u) ≤ M j+1
      rw [nj]
      have := mb j
      have := mb i
      omega
    have flow : M i*d i+y j+(r-M u-M (N.symm u)) =
        K u*(c-b-d (N.symm u))+y i+sg u := by
      have f : M i*d i+base (N.symm i)+(r-b-d (N i)) =
          K (N (N i))*(c-b-d (N i))+base i+sg (N (N i)) := fl i
      rw [gi,ni] at f
      rw [show r-M u-M (N.symm u)=r-b-d (N.symm u) by omega]
      change M i*d i+(base (N.symm i)+z)+_ = _+(base i+z)+_
      omega
    have cc := receiver (M:=M i) (J:=M j) (K:=K u) (d:=d i) (dj:=d j)
      (y:=y i) (yj:=y j) (ell:=c-b-d (N.symm u)) (s:=sg u)
      (cells:=r-M u-M (N.symm u)) ha gstep bulk extra long
      (mb i).1 (mb i).2 (mb j).2 ku.2.2 dk ku.2.1 (by omega)
      (dd i).1 (dd i).2 (dd j).1 (by omega) (by omega) (sb u) (by omega)
      (qb i) (qb j) flow
    exact ⟨mlim,cc.1,cc.2.1,cc.2.2.1,cc.2.2.2.1,cc.2.2.2.2,rfl⟩

theorem grid {a b c r t m D sig A S g w v : ℕ}
    (hr : expected a b c = r) (cert : Cert a b c r t m D sig A S g w v) :
    GridSpan a b c r := by
  rw [←hr]
  exact full75Grid193 (supply hr cert)
#print axioms grid
end RectangularH3.V24Central
