import MixedShortHit0853
import ExactBalancedWindow1015
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- Local mixed 75/78, exactly preserving the two rem branches and ordinary
j cost (a-3)K. The same function pal gives every owner its mark amount. -/
def shortAnyMixedPaletteRow1015 (a b c R : ℕ) (pal : ℕ → ℕ → ℕ → ℕ → ℕ)
    (x : Fin 6→ℕ) : Prop :=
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
  let ei:=if ri=0 then 0 else 1
  let ej:=if rj=0 then 0 else 1
  let rrj:=if rj=0 then dj else rj
  let pi:=mi-qi-ei
  let pj:=mj-qj-ej
  let K:=b-mg
  let ell:=c-b-(mp+mg-b)
  let core:=((pi+ei)*(di+1)-ri)+(qj*(dj+1)+ej*(rrj+1))
  2≤di ∧ di<K ∧ di<b-x 5 ∧ K+3≤pi ∧ (0<ri→2*di-ri≤pi) ∧
  mp+mg≤c ∧ pi+ei+qj+ej≤ell ∧
  (0<rj→(a-4)*K+pj+core≤K*ell) ∧
  (0<rj→pj+(K-min K (pj-(dj-rrj)))*ell+core≤K*ell) ∧
  (rj=0→(a-3)*K+core≤K*ell) ∧
  K*ell≤core+(R-mg-mp-pi-ei-qj-ej)

def allPhaseMixedHit1015 (a b c : ℕ) : Prop :=
  7≤a ∧
  let R:=expected a b c
  let m:=R/a
  ∃ pal : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ w : Fin 6→Fin 2,
    PhaseWord6Allowed1015 a R w →
      shortAnyMixedPaletteRow1015 a b c R pal (fun n=>m+(w n).val)

theorem mixed_short_of_all_phase1015 {a b c : ℕ}
    (h : allPhaseMixedHit1015 a b c) : mixedShortHit0853 a b c := by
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
  let eps:=fun u=>if rem u=0 then 0 else 1
  let rr:=fun u=>if rem u=0 then d u else rem u
  let pc:=fun u=>M u-q u-eps u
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
      let core:=((pc i+eps i)*(d i+1)-rem i)+(q j*(d j+1)+eps j*(rr j+1))
      2≤d i ∧ d i<K g ∧ d i<b-M (out i) ∧ K g+3≤pc i ∧
      (0<rem i→2*d i-rem i≤pc i) ∧ M p+M g≤c ∧
      pc i+eps i+q j+eps j≤ell g ∧
      (0<rem j→(a-4)*K g+pc j+core≤K g*ell g) ∧
      (0<rem j→pc j+(K g-min (K g) (pc j-(d j-rr j)))*ell g+core≤K g*ell g) ∧
      (rem j=0→(a-3)*K g+core≤K g*ell g) ∧
      K g*ell g≤core+(R-M g-M p-pc i-eps i-q j-eps j) := by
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
    change shortAnyMixedPaletteRow1015 a b c R pal (fun n=>m+(w n).val) at hrow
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
    simp only [shortAnyMixedPaletteRow1015,hx0,hx1,hx2,hx3,hx4,hx5,←hyi,←hyj,←hdi,←hdj,←hel] at hrow
    exact hrow
  let i:=fun g=>G.symm g
  let j:=fun g=>prev (i g)
  let p:=prev
  let core:=fun g=>((pc (i g)+eps (i g))*(d (i g)+1)-rem (i g))+
    (q (j g)*(d (j g)+1)+eps (j g)*(rr (j g)+1))
  let high:=fun g=>R-M g-M (p g)-pc (i g)-eps (i g)-q (j g)-eps (j g)
  let δ:=fun g=>K g*ell g-core g
  let σ:=fun g=>high g-δ g
  have hTarget (g : Fin a) :
      M (p g)+M g≤c ∧ pc (i g)+eps (i g)+q (j g)+eps (j g)≤ell g ∧
      (0<rem (j g)→(a-4)*K g+pc (j g)+core g≤K g*ell g) ∧
      (0<rem (j g)→pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-rr (j g))))*ell g+core g≤K g*ell g) ∧
      (rem (j g)=0→(a-3)*K g+core g≤K g*ell g) ∧
      K g*ell g≤core g+high g := by
    have hh:=(hLocal (i g)).2.2.2.2.2
    rw [show G (i g)=g from G.apply_symm_apply g] at hh
    exact hh
  refine ⟨ha,2,G,y,δ,σ,by decide,by omega,by omega,by omega,by omega,hG,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u; exact (hLocal u).1
  · intro u; exact (hLocal u).2.1
  · intro u; exact (hLocal u).2.2.1
  · intro u; exact (hLocal u).2.2.2.1
  · intro u hu; exact (hLocal u).2.2.2.2.1 hu
  · intro g; exact (hTarget g).1
  · intro g; exact (hTarget g).2.1
  · intro g
    change core g+δ g=K g*ell g
    have hb : core g≤K g*ell g := by
      by_cases hh : rem (j g)=0
      · have hh' := (hTarget g).2.2.2.2.1 hh
        omega
      · have hh' := (hTarget g).2.2.1 (Nat.pos_of_ne_zero hh)
        omega
    dsimp only [δ]
    omega
  · intro g hg
    have hL:=(hTarget g).2.2.1 hg
    change (a-4)*K g+pc (j g)≤δ g
    dsimp only [δ]
    omega
  · intro g hg
    have hL:=(hTarget g).2.2.2.1 hg
    change pc (j g)+(K g-min (K g) (pc (j g)-(d (j g)-rr (j g))))*ell g≤δ g
    dsimp only [δ]
    omega
  · intro g hg
    have hL:=(hTarget g).2.2.2.2.1 hg
    change (a-3)*K g≤δ g
    dsimp only [δ]
    omega
  · intro g
    have hU:=(hTarget g).2.2.2.2.2
    change δ g=high g-σ g
    dsimp only [δ,σ]
    omega

#print axioms mixed_short_of_all_phase1015
end RectangularH3.Backwards107
