import MarkedShortLedgerWindow0853
import BalancedSparseWord0853
namespace RectangularH3.Backwards107
open RectangularH3.EarlyTransport46

/-- A short palette on the actual consecutive owner counts; the value v
may depend on the numerical format but not on the owner label. -/
def shortMarkPalette0853 (m v xp x xn xnn : ℕ) : ℕ :=
  if x=m ∨ (xp=m ∧ xn=m+1 ∧ xnn=m+1) then v else 1

/-- Exact six-owner local row ledger: indexes 0,1,2,3,4,5 are the
previous-of-j, j, i, p, g and out-of-i labels. Only scalar integer
constraints appear. -/
def shortPaletteRow0853 (a b c R m v : ℕ) (x : Fin 6→ℕ) : Prop :=
  let mi:=x 2
  let mj:=x 1
  let mp:=x 3
  let mg:=x 4
  let di:=mi+mp-b
  let dj:=mj+mi-b
  let yi:=shortMarkPalette0853 m v (x 1) (x 2) (x 3) (x 4)
  let yj:=shortMarkPalette0853 m v (x 0) (x 1) (x 2) (x 3)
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

instance shortPaletteRowDecidable0853 (a b c R m v : ℕ) (x : Fin 6→ℕ) :
    Decidable (shortPaletteRow0853 a b c R m v x) := by
  unfold shortPaletteRow0853
  infer_instance

/-- For density in [2/3,3/4), these are the seven actual local
binary words. The predicate is independent of the number of owners. -/
def shortSevenPatternHit0853 (a b c : ℕ) : Prop :=
  7≤a ∧
  let R:=expected a b c
  let m:=R/a
  2*a≤3*(R%a) ∧ 4*(R%a)<3*a ∧
  ∃ v : ℕ, ∀ w : Fin 6→Fin 2, SparseWord6Allowed0853 w→
      shortPaletteRow0853 a b c R m v (fun n=>m+(w n).val)

/-- The seven common pattern conditions supply a single actual ledger
on ALL balanced cyclic owner labels, including the original wraparound. -/
theorem marked_short_window_of_seven_patterns0853 {a b c : ℕ}
    (h : shortSevenPatternHit0853 a b c) : markedShortWindowHit0853 a b c := by
  obtain ⟨ha,hlo,hhi,v,hpal⟩ := h
  let _ : NeZero a := ⟨by omega⟩
  let R:=expected a b c
  let m:=R/a
  let M:=balancedOwner100 a R
  let next:=finRotate a
  let prev:=next.symm
  let G : Equiv.Perm (Fin a) := finCycle (Fin.ofNat a 2)
  let out:=G.trans next
  let d:=fun u=>M u+M (next u)-b
  let y:=fun u=>shortMarkPalette0853 m v (M (prev u)) (M u) (M (next u)) (M (next (next u)))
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
    have hw : SparseWord6Allowed0853 w := balanced_sparse_word_allowed0853 ha hlo hhi start
    have hx : (fun n : Fin 6=>m+(w n).val)=x := by
      funext n
      exact (balanced_owner_bit_read0853 (by omega : 0<a) _).symm
    have hrow:=hpal w hw
    change shortPaletteRow0853 a b c R m v (fun n=>m+(w n).val) at hrow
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
    have hyi : y i=shortMarkPalette0853 m v (M j) (M i) (M p) (M g) := by
      change shortMarkPalette0853 m v (M j) (M i) (M (next i)) (M (next (next i)))=_
      rw [←hp,hpg]
    have hyj : y j=shortMarkPalette0853 m v (M (prev j)) (M j) (M i) (M p) := by
      change shortMarkPalette0853 m v (M (prev j)) (M j) (M (next j)) (M (next (next j)))=_
      rw [hj,←hp]
    have hdi : d i=M i+M p-b := by dsimp only [d];rw [←hp]
    have hdj : d j=M j+M i-b := by dsimp only [d];rw [hj]
    have hel : ell g=c-b-(M p+M g-b) := by
      change c-b-(M p+M (next p)-b)=_
      rw [hpg]
    simp only [shortPaletteRow0853,hx0,hx1,hx2,hx3,hx4,hx5,←hyi,←hyj,←hdi,←hdj,←hel] at hrow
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

theorem grid_of_short_seven_patterns0853 {a b c : ℕ} (h : shortSevenPatternHit0853 a b c) :
    GridSpan a b c (expected a b c) :=
  grid_of_marked_short_window0853 (marked_short_window_of_seven_patterns0853 h)

/-- The new variable-mark example is certified by SEVEN local arithmetic
tests for every cyclic owner, not by thirteen independent owner tests. -/
theorem short_seven_patterns_13_20_53_0853 : shortSevenPatternHit0853 13 20 53 := by
  refine ⟨by decide,by decide,by decide,7,?_⟩
  intro w hw
  rcases (sparse_word6_seven_cases0853 w).mp hw with h|h|h|h|h|h|h <;>
    rw [h] <;> decide +kernel


/-- Exact constant-size arithmetic test for a common palette over ALL
permitted six-bit words. This is not a necessity claim for arbitrary y. -/
def shortPaletteSevenRows0853 (a b c R m v : ℕ) : Prop :=
  let test:=fun w : Fin 6→Fin 2=>
    shortPaletteRow0853 a b c R m v (fun n=>m+(w n).val)
  test ![0,1,1,0,1,1] ∧ test ![0,1,1,1,0,1] ∧
  test ![1,0,1,1,0,1] ∧ test ![1,0,1,1,1,0] ∧
  test ![1,1,0,1,1,0] ∧ test ![1,1,0,1,1,1] ∧
  test ![1,1,1,0,1,1]

theorem short_palette_seven_rows_iff0853 (a b c R m v : ℕ) :
    (∀ w : Fin 6→Fin 2, SparseWord6Allowed0853 w →
      shortPaletteRow0853 a b c R m v (fun n=>m+(w n).val)) ↔
      shortPaletteSevenRows0853 a b c R m v := by
  constructor
  · intro h
    exact ⟨h ![0,1,1,0,1,1] (by decide +kernel),h ![0,1,1,1,0,1] (by decide +kernel),
      h ![1,0,1,1,0,1] (by decide +kernel),h ![1,0,1,1,1,0] (by decide +kernel),
      h ![1,1,0,1,1,0] (by decide +kernel),h ![1,1,0,1,1,1] (by decide +kernel),
      h ![1,1,1,0,1,1] (by decide +kernel)⟩
  · intro h w hw
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    rcases (sparse_word6_seven_cases0853 w).mp hw with h|h|h|h|h|h|h
    · rw [h];exact h1
    · rw [h];exact h2
    · rw [h];exact h3
    · rw [h];exact h4
    · rw [h];exact h5
    · rw [h];exact h6
    · rw [h];exact h7

/-- Fixed explicit mark voltage, seven scalar rows only. This is a
parameter-independent finite test (no owner-vector search). -/
def shortCanonicalSevenRows0853 (a b c : ℕ) : Prop :=
  let R:=expected a b c
  let m:=R/a
  let v:=2*m-b+3
  7≤a ∧ 2*a≤3*(R%a) ∧ 4*(R%a)<3*a ∧
    shortPaletteSevenRows0853 a b c R m v

theorem all_marked_short_of_canonical_seven_rows0853 {a b c : ℕ}
    (h : shortCanonicalSevenRows0853 a b c) :
    allMarkedShortHit0812 a b c := by
  obtain ⟨ha,hlo,hhi,hrows⟩ := h
  apply all_marked_short_window_iff0853.mpr
  apply marked_short_window_of_seven_patterns0853
  exact ⟨ha,hlo,hhi,2*(expected a b c/a)-b+3,
    (short_palette_seven_rows_iff0853 _ _ _ _ _ _).mpr hrows⟩

theorem grid_of_short_canonical_seven_rows0853 {a b c : ℕ}
    (h : shortCanonicalSevenRows0853 a b c) :
    GridSpan a b c (expected a b c) :=
  grid_of_all_marked_short_hit0812 (all_marked_short_of_canonical_seven_rows0853 h)

#print axioms all_marked_short_of_canonical_seven_rows0853
#print axioms grid_of_short_canonical_seven_rows0853

#print axioms marked_short_window_of_seven_patterns0853
#print axioms grid_of_short_seven_patterns0853
#print axioms short_seven_patterns_13_20_53_0853
end RectangularH3.Backwards107
