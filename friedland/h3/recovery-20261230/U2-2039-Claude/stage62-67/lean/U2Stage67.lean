import U2Stage64
import U2Price66
open RectangularH3.U2Jan
open RectangularH3 RectangularH3.ThirdV RectangularH3.Reduction980
open RectangularH3.PaperPencil RectangularH3.SharedSpine
namespace RectangularH3.SmallW.Raw.SharedBB
open Matrix Module Submodule
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 75000
noncomputable section
variable {a b r E k L h n p g w z D d σ ρ u m:ℕ}

theorem prepared67 (hb:57≤b) (lo:L≤d+1) (up:3*d<4*L)
    (hl:L+2=7+b) (eq:E=L+d) (sum:r+E=7*b)
    (T:SevenTests):ApproxCover 7 b r 5 E (37*(L+3-d)):=by
  classical
  let u:=d-(L+3)
  let v:=L+3-d
  let xs:=rest7 b u v
  obtain ⟨n,ok⟩:=selected7 (b:=b) (show u=0 ∨ v=0 by omega)
  have A:Layout.Allocation 7 b r E 5 pivot7 xs:=alloc7 (by omega) hl (by omega) sum
  let ρ (i j:Fin (xs.length+1)):ℕ:=(if i=0 then score7 (Layout.cells pivot7 xs j) else 0)+
    (if j=0 then back7 (Layout.cells pivot7 xs i) else 0)
  apply approximate (pack (by decide) hl A) (by omega) (by omega) (by omega) (by decide:0<5)
    hl sum (by omega) (by omega) ρ
  · intro i j
    erw [packQuery (A:=A) (i:=i) (l:=j)]
    have test:=array7 T ok (Layout.decode i) (Layout.decode j)
    have mark (k : Fin (xs.length+1)) :
        (Layout.decode (xs:=xs) k).isNone = decide (k=0) := Layout.marked (xs:=xs) k
    erw [mark i,mark j] at test
    simp only [decide_eq_true_eq] at test
    exact test
  have whole:(∑i,∑j,ρ i j)=100+u*20+v*17:=by
    have bs:(∑i:Fin (xs.length+1),∑j:Fin (xs.length+1),if j=0 then back7 (Layout.cells pivot7 xs i) else 0)=
        ((pivot7::xs).map back7).sum:=by rw [Finset.sum_comm];exact singleRow7 back7 xs
    simp only [ρ,Finset.sum_add_distrib]
    erw [bs,singleRow7]
    let ys : List (ℕ × ℕ) := (5,23) :: ((List.replicate u (3,7) ++ List.replicate v (1,1)) ++
      List.replicate (b-5-3*u-v) (1,2))
    change (ys.map (fun z => if z.1=5 then 100 else if z.1=3 then 20 else 0)).sum +
      (ys.map (fun z => if z.2=1 then 17 else 0)).sum = 100 + u*20 + v*17
    simp [ys,List.sum_replicate]
  rw [whole]
  omega

theorem grid67 {c:ℕ} (hb:57≤b) (lo:L≤d+1) (up:3*d<4*L)
    (hl:L+2=7+b) (eq:E=L+d) (sum:r+E=7*b) (cost:c*E≤r*L)
    (T:SevenTests)
    (sufficient:∀ {h p g:ℕ},h+c=r→0<g→g≤p→g≤d→p≤c→p≤E→p-g≤L→
      1+h*p-r*g≤p*(d-g)→Margin p g (L-(p-g)) E (1+h*p-r*g) (37*(L+3-d))) :GridSpan 7 b c r:=by
  classical
  have approx:=prepared67 hb lo (by omega) hl eq sum T
  obtain ⟨ha,_,e,x,y,s,N,hN,t,den⟩:=approx
  have hr:0<r:=by omega
  have cr:c≤r:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
    exact (Nat.mul_le_mul_left c (show L≤E by omega)).trans cost
  obtain ⟨n,f,hit,all⟩:=SharedAA.coverCells (a:=7) (show 5<b by omega)
  let h:=r-c
  have supply:LooseCov 7 b r h 5 n E f t:=shiftedSupply f hit t den
  by_contra bad
  let I:={q:Fin (E+1)×Fin (E+1) // q.2.val≤q.1.val ∧ q.1.val-q.2.val≤L ∧
    Margin q.1.val q.2.val (L-(q.1.val-q.2.val)) E (1+h*q.1.val-r*q.2.val) N}
  have valid (i:I):Contact.Generic (fun u:SmallVVars 7 b r h→ℂ=>
      ∀F P,¬SmallVContact u F P i.val.1.val i.val.2.val):=
    rejectMore ha (by omega) hl (by omega) i.property.1 i.property.2.1 i.property.2.2 f all t supply
  obtain ⟨u,F,P,p,g,exclude,con,hg,gp,gd,pc,pe,room,high,_⟩:=
    smallVContact (h:=h) (by omega) (by omega) hr (Nat.sub_add_cancel cr) sum hl eq bad
      (Contact.generic_forall valid)
  have margin:Margin p g (L-(p-g)) E (1+h*p-r*g) (37*(L+3-d)):=by
    exact sufficient (h:=h) (Nat.sub_add_cancel cr) hg gp gd pc pe room high
  have cut:Margin p g (L-(p-g)) E (1+h*p-r*g) N:=by
    intro t H z th tp dz
    have q:=margin th tp dz
    omega
  let i:I:=⟨(⟨p,by omega⟩,⟨g,by omega⟩),gp,room,cut⟩
  exact exclude i F P con

theorem seven67 {c:ℕ} (st:Strict 7 b c) (hb:96≤b)
    (pos:7*b<3*deficit 7 b c) (top:3*deficit 7 b c<7*RectangularH3.L 7 b)
    (step:5*(3*deficit 7 b c-7*b)+60≤RectangularH3.L 7 b) :
    GridSpan 7 b c (expected 7 b c):=by
  have hl : RectangularH3.L 7 b+2=7+b:=by unfold RectangularH3.L;omega
  have eq : deficit 7 b c = RectangularH3.L 7 b + (deficit 7 b c - RectangularH3.L 7 b) := by omega
  obtain ⟨sum,cost,_⟩ := Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  refine grid67 (by omega) (by omega) (by omega) hl eq sum cost (tests7Of Cert.answerBB77001) ?_
  intro h p g hc hg gp gd pc pe room high
  have low:1+expected 7 b c*(p-g)≤1+h*p-expected 7 b c*g+c*p:=by
    have t:=congrArg (fun x=>x*p) hc
    have y:=Nat.mul_le_mul_left (expected 7 b c) gp
    rw [Nat.mul_sub]
    simp only [add_mul] at t
    omega
  obtain ⟨N,K,v,C,hn,nk,va,pr,safe,cap,k₁,k₂⟩:=
    price66 (by omega) hl pos top step eq sum cost
  have less:=smallV719Frac eq (by omega) (by omega) (by omega) cost hg gp gd pc pe room low high hn k₁ k₂
  intro t H z th tp dz
  have gain:=gain65 nk va (by omega) pr safe (by omega) (by omega:p+(RectangularH3.L 7 b-(p-g))=g+RectangularH3.L 7 b) th tp dz
  rw [show 37*(RectangularH3.L 7 b+3-(deficit 7 b c-RectangularH3.L 7 b))=0 by omega,add_zero]
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [Nat.add_assoc _ (H*(p-t)) (z*g),Nat.mul_add]
  omega

#print axioms prepared67
#print axioms grid67
#print axioms seven67
end
end RectangularH3.SmallW.Raw.SharedBB
