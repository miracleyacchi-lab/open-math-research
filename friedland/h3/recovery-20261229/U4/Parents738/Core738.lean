import FourGap43
import Phase738

open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.Backwards107.YearEnd RectangularH3.V24Central
namespace RectangularH3.CentralC54
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

/-- The lower phase in §8.73 is cheap enough at the actual floor degree. -/
theorem pay {a b t m D:ℕ} (hb:440≤b) (bw:9*a≤b) (sh:100*t≤20*b)
    (hd:2*m=b+D) (dl:14≤D) (du:10*D≤b+10) (est:100*t<243*(D+2)) :
    H3Split28.Fits a b t m D := by
  let T:=max (a+b-2+t-b-D) (2*m+2-b)
  let E:=m+2*(2*b+t+a)+2
  refine ⟨by omega,?_⟩
  change 4*D*T+E≤2*D*m
  have key:∃ k:ℕ, k≤D ∧ 4*k*T+E≤2*k*m := by
    by_cases f:D≤16
    · exact ⟨14,by omega,by unfold T E;omega⟩
    by_cases f:D≤21
    · exact ⟨17,by omega,by unfold T E;omega⟩
    by_cases f:D≤27
    · exact ⟨22,by omega,by unfold T E;omega⟩
    by_cases f:D≤32
    · exact ⟨28,by omega,by unfold T E;omega⟩
    exact ⟨33,by omega,by unfold T E;omega⟩
  obtain ⟨k,kd,p⟩:=key
  have pos:0<k:=by
    by_contra! n
    rw [show k=0 by omega] at p
    unfold E at p
    omega
  have lt:2*T≤m:=by
    apply Nat.le_of_mul_le_mul_left _ pos
    have u:4*k*T≤2*k*m:=by omega
    nlinarith only [u]
  have z:=Nat.mul_le_mul_left (D-k) lt
  nlinarith only [p,z,congrArg (fun n:ℕ=>n*m) (Nat.sub_add_cancel kd),
      congrArg (fun n:ℕ=>n*T) (Nat.sub_add_cancel kd)]

/-- Choose the number of receiver blocks uniformly in the five subranges. -/
theorem choose {a b c t m D:ℕ} (ha:27≤a) (hb:440≤b) (bw:9*a≤b)
    (hc:a+b-2+t=c) (cap:c+6≤2*(a+b-2)) (hd:2*m=b+D) (lim:3*D+32≤b)
    (pl:20*b<100*t) (lb:∀ x y:ℕ, x*(a+b-2+c)≤y*t → 0<x → x*b<y*(D+2))
    (up:D*(a+b-2+c)<b*t+(a+b-2+c)) :
    ∃ g : ℕ, g≤30 ∧ (g+1)*(c-b-D) ≤ 21*m ∧ g+4≤D ∧ 2*(D+2)+g≤m ∧
      (2*b+t+a)/D≤g ∧ 4*b<49*(D+2) ∧ b+D+2≤c := by
  let W:=a+b-2+c
  have d:=lb 4 49 (by omega) (by decide)
  have ed:b+D+2≤c:=by
    have et:D≤t+1:=by
      apply Nat.le_of_mul_le_mul_right _ (show 0<W by unfold W;omega)
      have v:=Nat.mul_le_mul_right t (show b≤W by unfold W;omega)
      unfold W at *
      nlinarith only [up,v]
    omega
  by_cases h0:10*t≤3*b
  · have z:5*t≤1*W:=by unfold W;omega
    have q:5*D<1*b+5:=by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      unfold W at *
      nlinarith only [up,Nat.mul_le_mul_left b z]
    refine ⟨30,by decide,?_,by omega,by omega,?_,d,ed⟩
    · change 31*(c-b-D)≤21*m;omega
    · rw [Nat.div_le_iff_le_mul (by omega:0<D)]
      by_cases low:4*t≤b
      · omega
      have mid:=lb 1 10 (by omega) (by decide)
      omega
  have d1:=lb 2 17 (by omega) (by decide)
  by_cases h1:20*t≤9*b
  · have z:5*t≤1*W:=by unfold W;omega
    have q:5*D<1*b+5:=by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      unfold W at *
      nlinarith only [up,Nat.mul_le_mul_left b z]
    refine ⟨22,by decide,?_,by omega,by omega,?_,d,ed⟩
    · change 23*(c-b-D)≤21*m;omega
    · rw [Nat.div_le_iff_le_mul (by omega:0<D)]
      omega
  have d2:=lb 1 6 (by omega) (by decide)
  by_cases h2:10*t≤7*b
  · have z:10*t≤3*W:=by unfold W;omega
    have q:10*D<3*b+10:=by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      unfold W at *
      nlinarith only [up,Nat.mul_le_mul_left b z]
    refine ⟨17,by decide,?_,by omega,by omega,?_,d,ed⟩
    · change 18*(c-b-D)≤21*m;omega
    · rw [Nat.div_le_iff_le_mul (by omega:0<D)]
      omega
  have d3:=lb 4 17 (by omega) (by decide)
  by_cases h3:20*t≤17*b
  · have z:10*t≤3*W:=by unfold W;omega
    have q:10*D<3*b+10:=by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      unfold W at *
      nlinarith only [up,Nat.mul_le_mul_left b z]
    refine ⟨13,by decide,?_,by omega,by omega,?_,d,ed⟩
    · change 14*(c-b-D)≤21*m;omega
    · rw [Nat.div_le_iff_le_mul (by omega:0<D)]
      omega
  have d4:=lb 11 40 (by omega) (by decide)
  refine ⟨11,by decide,?_,by omega,by omega,?_,d,ed⟩
  · change 12*(c-b-D)≤21*m;omega
  · rw [Nat.div_le_iff_le_mul (by omega:0<D)]
    omega
/-- The reflected construction and the lower phase cover every admissible
    rank with 32 units of clearance in the degree test. -/
theorem grid {a b c:ℕ} (ha:27≤a) (hb:440≤b) (bw:9*a≤b)
    (lo:L a b+5≤c) (hi:3*b<deficit a b c)
    (lim:3*(2*(expected a b c/a)-b)+32≤b) : GridSpan a b c (expected a b c) := by
  by_cases p:c≤L a b+27 ∨ 2*(expected a b c/a)-b<14
  · exact initial4 (by omega) (by omega) lo p
  let t:=c-L a b
  let r:=expected a b c
  let m:=r/a
  let D:=2*m-b
  let W:=a+b-2+c
  have hc:a+b-2+t=c:=by unfold t L;unfold L at lo;omega
  change 3*D+32≤b at lim
  have dl:14≤D:=by unfold D m r;omega
  have hd:2*m=b+D:=by unfold D at *;omega
  obtain ⟨bot,top⟩:=degree13 (by omega) (by omega) hc (show expected a b c=r from rfl)
      (show r/a=m from rfl)
  have low:b*t<(D+2)*W:=by
    rw [hd,show b+D+2=b+(D+2) by omega,Nat.add_mul b] at bot
    unfold W;omega
  have up:D*W<b*t+W:=by
    rw [hd,Nat.add_mul,Nat.add_mul,one_mul] at top
    unfold W;omega
  have cap:c+6≤2*(a+b-2):=by
    have clip:=Nat.mul_le_mul_right W (show 3*(D+2)+26≤b by omega)
    have key:3*t+12≤W:=by
      apply Nat.le_of_mul_le_mul_left _ (show 0<b by omega)
      have hW: b≤W:=by unfold W;omega
      nlinarith only [low,clip,hW,show 0<b by omega]
    unfold W at key
    omega
  by_cases sh:100*t≤20*b
  · have hn:100*W≤243*b:=by unfold W;omega
    have est:100*t<243*(D+2):=by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      nlinarith only [low,Nat.mul_le_mul_left (D+2) hn]
    have du:10*D≤b+10:=by
      apply Nat.le_of_mul_le_mul_right _ (show 0<W by unfold W;omega)
      nlinarith only [up,Nat.mul_le_mul_left b (show 10*t≤W by unfold W;omega)]
    exact H3Split28.grid ⟨by omega,by omega,by omega,lo,by unfold t at sh;omega,by unfold D m r at dl;omega,
      pay hb bw sh hd dl du est⟩ hi
  have lb (x y:ℕ) (z:x*W≤y*t) (xp:0<x):x*b<y*(D+2):=by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    nlinarith only [Nat.mul_le_mul_left (D+2) z, Nat.mul_lt_mul_of_pos_left low xp]
  obtain ⟨g,gl,price,gstep,room,quot,d,ed⟩:=choose ha hb bw hc cap hd lim (by omega) lb up
  let sig:=r*(a+b-2+c)-a*b*c
  let A:=2*b+t+a
  let S:=b/6
  let v:=(a-3)*m-g-S-4
  have ml:m*a≤r:=Nat.div_mul_le_self r a
  have sl:sig/a+1≤S:=by
    obtain ⟨hl,hu⟩:=native_rank_slack_738 a b c (by omega) (by omega)
    unfold S sig r
    rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul (by omega)]
    have := Nat.mul_le_mul_left (b/6) ha
    omega
  have aa:=sharpA13 (a:=a) (b:=b) (t:=t) (by omega)
  have left:24*m≤(a-3)*m:=Nat.mul_le_mul_right m (by omega)
  have s6:S≤b/6:=le_rfl
  have cash:v+(m+1)+g+1+S+b+(D+2)≤r:=by
    have id:(a-3)*m+3*m=m*a:=by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega),Nat.mul_comm]
    unfold v
    omega
  have vp:23*m+1≤v:=by unfold v;omega
  have bulk:(a-3)*(b-m)+(D+2)≤v:=by
    have id:(a-3)*(b-m)+(a-3)*D=(a-3)*m:=by
      rw [←Nat.mul_add,show b-m+D=m by omega]
    have floor:=Nat.mul_le_mul_right D (show 24≤a-3 by omega)
    unfold v
    omega
  have lg:(D+2)-1+g*(b-m-D-1)+(b-m-1)≤v:=by
    have z:=Nat.mul_le_mul gl (show b-m-D-1≤m-2*D by omega)
    unfold v
    omega
  exact V24Central.grid (t:=t) (D:=D) (m:=m) (sig:=sig) (S:=S) (A:=A) (v:=v) (g:=g) (w:=0)
      rfl ⟨by omega,by omega,hc,rfl,hd,rfl,sl,aa,.inl (by omega),ed,gstep,room,by omega,
       by change (2*b+t+a)/D≤g;exact quot,bulk,by omega,lg,cash⟩
#print axioms RectangularH3.CentralC54.grid
end RectangularH3.CentralC54
