import MarkedShortSevenPattern0853
import ExactBalancedWindow1015
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

def shortAnyPaletteRow1015 (a b c R : ℕ) (pal : ℕ → ℕ → ℕ → ℕ → ℕ) (x : Fin 6→ℕ) : Prop :=
  let mi:=x 2
  let mj:=x 1
  let mp:=x 3
  let mg:=x 4
  let di:=mi+mp-b
  let dj:=mj+mi-b
  let yi:=pal (x 1) (x 2) (x 3) (x 4)
  let yj:=pal (x 0) (x 1) (x 2) (x 3)
  let qi:=yi/di
  let qj:=yj/dj
  let ri:=yi%di
  let rj:=yj%dj
  let pi:=mi-qi-1
  let pj:=mj-qj-1
  let K:=b-mg
  let ell:=c-b-(mp+mg-b)
  let core:=((pi+1)*(di+1)-ri)+(qj*(dj+1)+(rj+1))
  2≤di ∧ di<K ∧ di<b-x 5 ∧ K+3≤pi ∧ 2*di-ri≤pi ∧
  mp+mg≤c ∧ 0<ri ∧ 0<rj ∧ pi+1+qj+1≤ell ∧
  (a-4)*K+pj+core≤K*ell ∧
  pj+(K-min K (pj-(dj-rj)))*ell+core≤K*ell ∧
  K*ell≤core+(R-mg-mp-pi-1-qj-1)

/-- General whole-roster short gate, without the density restriction or a
prescribed mark voltage. Every possible consecutive six-word phase is tested;
one function pal supplies the same mark on every repeated local owner pattern. -/
def allPhaseShortHit1015 (a b c : ℕ) : Prop :=
  7≤a ∧
  let R:=expected a b c
  let m:=R/a
  ∃ pal : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ w : Fin 6→Fin 2,
    PhaseWord6Allowed1015 a R w →
      shortAnyPaletteRow1015 a b c R pal (fun n=>m+(w n).val)

theorem marked_short_window_of_all_phase1015 {a b c : ℕ}
    (h : allPhaseShortHit1015 a b c) : markedShortWindowHit0853 a b c := by
  obtain ⟨ha,pal,hpal⟩ := h
  let _ : NeZero a := ⟨by omega⟩
  let R:=expected a b c
  let m:=R/a
  let M:=balancedOwner100 a R
  let next:=finRotate a
  let prev:=next.symm
  let G : Equiv.Perm (Fin a) := finCycle (Fin.ofNat a 2)
  let out:=G.trans next
  let d:=fun u=>M u+M (next u)-b
  let y:=fun u=>pal (M (prev u)) (M u) (M (next u)) (M (next (next u)))
  let q:=fun u=>y u/d u
  let rem:=fun u=>y u%d u
  let pc:=fun u=>M u-q u-1
  let ell:=fun g=>c-b-d (prev g)
  let K:=fun g=>b-M g
  have hG (i : Fin a) : G i=i+Fin.ofNat a 2 := rfl
  have hgNN (i : Fin a) : G i=next (next i) := by
    have hval : (Fin.ofNat a 2).val=2 := by
      rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
    have h := congrFun (finCycle_eq_finRotate_iterate (k:=Fin.ofNat a 2)) i
    rw [hval] at h
    exact h
  have hLocal (i : Fin a) :
      let j:=prev i
      let g:=G i
      let p:=prev g
      let core:=((pc i+1)*(d i+1)-rem i)+(q j*(d j+1)+(rem j+1))
      2≤d i ∧ d i<K g ∧ d i<b-M (out i) ∧ K g+3≤pc i ∧
      2*d i-rem i≤pc i ∧ M p+M g≤c ∧
      0<rem i ∧ 0<rem j ∧ pc i+1+q j+1≤ell g ∧
      (a-4)*K g+pc j+core≤K g*ell g ∧
      pc j+(K g-min (K g) (pc j-(d j-rem j)))*ell g+core≤K g*ell g ∧
      K g*ell g≤core+(R-M g-M p-pc i-1-q j-1) := by
    let j:=prev i
    let g:=G i
    let p:=prev g
    have hp : p=next i := by
      change next.symm (G i)=next i
      rw [hgNN,next.symm_apply_apply]
    have hj : next j=i := next.apply_symm_apply i
    have hpg : next p=g := next.apply_symm_apply g
    have ho : out i=next g := rfl
    let start:=prev j
    let w:=balancedSparseWord0853 a R start
    let x:=fun n : Fin 6=>M (next^[n.val] start)
    have hw : PhaseWord6Allowed1015 a R w := balanced_phase_word_allowed1015 ha start
    have hx : (fun n : Fin 6=>m+(w n).val)=x := by
      funext n
      exact (balanced_owner_bit_read0853 (by omega : 0<a) _).symm
    have hrow:=hpal w hw
    change shortAnyPaletteRow1015 a b c R pal (fun n=>m+(w n).val) at hrow
    rw [hx] at hrow
    have hx0 : x 0=M (prev j) := rfl
    have hx1 : x 1=M j := by
      change M (next (prev j))=M j
      rw [next.apply_symm_apply]
    have hx2 : x 2=M i := by
      change M (next (next (prev j)))=M i
      rw [next.apply_symm_apply,hj]
    have hx3 : x 3=M p := by
      change M (next (next (next (prev j))))=M p
      rw [next.apply_symm_apply,hj,hp]
    have hx4 : x 4=M g := by
      change M (next (next (next (next (prev j)))))=M g
      rw [next.apply_symm_apply,hj,←hp,hpg]
    have hx5 : x 5=M (out i) := by
      change M (next (next (next (next (next (prev j))))))=M (out i)
      rw [next.apply_symm_apply,hj,←hp,hpg,ho]
    have hyi : y i=pal (M j) (M i) (M p) (M g) := by
      change pal (M j) (M i) (M (next i)) (M (next (next i)))=_
      rw [←hp,hpg]
    have hyj : y j=pal (M (prev j)) (M j) (M i) (M p) := by
      change pal (M (prev j)) (M j) (M (next j)) (M (next (next j)))=_
      rw [hj,←hp]
    have hdi : d i=M i+M p-b := by dsimp only [d];rw [←hp]
    have hdj : d j=M j+M i-b := by dsimp only [d];rw [hj]
    have hel : ell g=c-b-(M p+M g-b) := by
      change c-b-(M p+M (next p)-b)=_
      rw [hpg]
    simp only [shortAnyPaletteRow1015,hx0,hx1,hx2,hx3,hx4,hx5,←hyi,←hyj,←hdi,←hdj,←hel] at hrow
    exact hrow
  have hPos (u : Fin a) : 0<rem u := (hLocal u).2.2.2.2.2.2.1
  have hrem (u : Fin a) : rem u≠0 := Nat.ne_of_gt (hPos u)
  refine ⟨ha,2,G,y,by decide,by omega,by omega,by omega,by omega,hG,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u; exact (hLocal u).1
  · intro u; exact (hLocal u).2.1
  · intro u; exact (hLocal u).2.2.1
  · intro u
    change K (G u)+3≤M u-q u-(if rem u=0 then 0 else 1)
    simp only [hrem,if_false]
    exact (hLocal u).2.2.2.1
  · intro u _
    change 2*d u-rem u≤M u-q u-(if rem u=0 then 0 else 1)
    simp only [hrem,if_false]
    exact (hLocal u).2.2.2.2.1
  · intro g
    have hh:=(hLocal (G.symm g)).2.2.2.2.2.1
    rw [G.apply_symm_apply] at hh
    exact hh
  · intro g; exact hPos (G.symm g)
  · intro g; exact hPos (prev (G.symm g))
  · intro g
    let i:=G.symm g
    let j:=prev i
    change (M i-q i-(if rem i=0 then 0 else 1))+(if rem i=0 then 0 else 1)+
      q j+(if rem j=0 then 0 else 1)≤ell g
    simp only [hrem,if_false]
    have hh:=(hLocal i).2.2.2.2.2.2.2.2.1
    change pc i+1+q j+1≤ell (G i) at hh
    rw [show G i=g from G.apply_symm_apply g] at hh
    exact hh
  · intro g
    let i:=G.symm g
    let j:=prev i
    change (a-4)*K g+(M j-q j-(if rem j=0 then 0 else 1))+
      (((M i-q i-(if rem i=0 then 0 else 1)+(if rem i=0 then 0 else 1))*(d i+1)-
        (if rem i=0 then d i else rem i))+
        (q j*(d j+1)+(if rem j=0 then 0 else 1)*((if rem j=0 then d j else rem j)+1)))≤K g*ell g
    simp only [hrem,if_false,one_mul]
    have hh:=(hLocal i).2.2.2.2.2.2.2.2.2.1
    rw [show G i=g from G.apply_symm_apply g] at hh
    exact hh
  · intro g
    let i:=G.symm g
    let j:=prev i
    let pj:=M j-q j-(if rem j=0 then 0 else 1)
    change pj+(K g-min (K g) (pj-(d j-(if rem j=0 then d j else rem j))))*ell g+
      (((M i-q i-(if rem i=0 then 0 else 1)+(if rem i=0 then 0 else 1))*(d i+1)-
        (if rem i=0 then d i else rem i))+
        (q j*(d j+1)+(if rem j=0 then 0 else 1)*((if rem j=0 then d j else rem j)+1)))≤K g*ell g
    dsimp only [pj]
    simp only [hrem,if_false,one_mul]
    have hh:=(hLocal i).2.2.2.2.2.2.2.2.2.2.1
    rw [show G i=g from G.apply_symm_apply g] at hh
    exact hh
  · intro g
    let i:=G.symm g
    let j:=prev i
    change K g*ell g≤
      (((M i-q i-(if rem i=0 then 0 else 1)+(if rem i=0 then 0 else 1))*(d i+1)-
        (if rem i=0 then d i else rem i))+
        (q j*(d j+1)+(if rem j=0 then 0 else 1)*((if rem j=0 then d j else rem j)+1)))+
      (R-M g-M (prev g)-(M i-q i-(if rem i=0 then 0 else 1))-
        (if rem i=0 then 0 else 1)-q j-(if rem j=0 then 0 else 1))
    simp only [hrem,if_false,one_mul]
    have hh:=(hLocal i).2.2.2.2.2.2.2.2.2.2.2
    rw [show G i=g from G.apply_symm_apply g] at hh
    exact hh

theorem grid_of_all_phase_short1015 {a b c : ℕ} (h : allPhaseShortHit1015 a b c) :
    GridSpan a b c (expected a b c) :=
  grid_of_marked_short_window0853 (marked_short_window_of_all_phase1015 h)


theorem all_marked_short_of_all_phase1015 {a b c : ℕ} (h : allPhaseShortHit1015 a b c) :
    allMarkedShortHit0812 a b c :=
  all_marked_short_window_iff0853.mpr (marked_short_window_of_all_phase1015 h)

#print axioms marked_short_window_of_all_phase1015
#print axioms all_marked_short_of_all_phase1015
#print axioms grid_of_all_phase_short1015
end RectangularH3.Backwards107
