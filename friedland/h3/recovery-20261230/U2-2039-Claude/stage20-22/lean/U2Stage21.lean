import U2Stage20
open RectangularH3 RectangularH3.ThirdV RectangularH3.Reduction980
open RectangularH3.PaperPencil RectangularH3.SharedSpine
namespace RectangularH3.SmallW.Raw.SharedBB
open Matrix Module Submodule
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 75000
noncomputable section
variable {a b r E k L h n p g w z D d σ ρ u m:ℕ}

/-- In the a=7 strip at distance at most five above the line d=L, use
    the individual cap g ≤ d in addition to the joint cap p ≤ E. -/
theorem gain460jan {t:ℕ} (lb:210≤L) (gd:g≤L+5) (pg:p=g+w) (ml:m+w=L)
    (th:t+h=20) (tp:t≤p) (dz:5*m≤z+2*h) :
    460*m*g≤100*(h*(p-t)+z*g):=by
  have via (q R:Nat) (left:q*g≤R*(p-t))
      (right:R*(460*m)≤100*(q*h+R*z)) (pos:0<R):
      460*m*g≤100*(h*(p-t)+z*g):=by
    apply Nat.le_of_mul_le_mul_left _ pos
    have lc:=Nat.mul_le_mul_right h left
    have rc:=Nat.mul_le_mul_right g right
    nlinarith only [rc,Nat.mul_le_mul_left 100 lc]
  by_cases big:100≤m
  · apply via 0 1 <;> omega
  by_cases mid:40≤m
  · apply via 120 100 <;> omega
  by_cases sm:20≤m
  · apply via 160 100 <;> omega
  by_cases med:18≤m
  · apply via 164 100 <;> omega
  by_cases tiny:10≤m
  · apply via 180 100 <;> omega
  apply via 184 100 <;> omega

theorem gainMiddleJan {t:ℕ} (lb:210≤L) (gd:g≤L+5) (pg:p=g+w) (ml:m+w=L)
    (th:t+h=20) (tp:t≤p) (dz:5*m≤z+2*h) (hg:1≤g) (hm:1≤m)
    (lo:150≤m*g) (hi:m*g≤250) :
    401*(m*g)+14800≤100*(h*(p-t)+z*g):=by
  by_cases one:m=1
  · subst m
    rw [Nat.one_mul] at lo hi ⊢
    by_cases h3:3≤h
    · have v:=Nat.mul_le_mul_right (p-t) h3
      omega
    rcases (show h=0 ∨ h=1 ∨ h=2 by omega) with rfl|rfl|rfl
    · have v:=Nat.mul_le_mul_right g (show 5≤z by omega)
      omega
    · have v:=Nat.mul_le_mul_right g (show 3≤z by omega)
      omega
    have v:=Nat.mul_le_mul_right g (show 1≤z by omega)
    omega
  by_cases big:190≤m
  · have v:=Nat.mul_le_mul_right g (show 5*m≤z+40 by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at v
    have q:=Nat.mul_le_mul_right g big
    omega
  have bound:m+g≤190:=by
    by_cases b:g=1
    · omega
    have v : 0≤((m:ℤ)-2)*(g-2) := mul_nonneg (by omega) (by omega)
    zify at hi ⊢
    nlinarith only [hi,v]
  have v:=Nat.mul_le_mul_right g dz
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at v
  have u:=Nat.mul_le_mul_left h (show 2*g≤p-t by omega)
  rw [Nat.mul_left_comm h 2 g] at u
  omega

theorem pricesJan (lp:210≤L) (lo:L≤d+1) (hi:d≤L+5) (eq:E=L+d)
    (vol:r+E+35=7*L):
    100*(E*E)≤401*d*L ∧ 100*(E*r)≤401*min d L*(r-E):=by
  have large : 209≤d := by omega
  constructor
  · have sq : E*E≤4*d*L+25 := by
      rw [eq]
      zify at lo hi ⊢
      nlinarith only [show 0≤((L:ℤ)+5-d)*(d+1-L) from
        mul_nonneg (by omega) (by omega),lo,hi]
    have :=Nat.mul_le_mul large lp
    rw [Nat.mul_assoc 4] at sq
    rw [Nat.mul_assoc 401]
    omega
  have ub:E≤2*L+5:=by omega
  have lb:L≤min d L+1:=by omega
  have rle:r≤5*L:=by omega
  have e:3*L≤r-E+45:=by omega
  nlinarith only [Nat.mul_le_mul ub rle,Nat.mul_le_mul_left (r-E) lb,
    Nat.mul_le_mul_left L e,show r-E≤5*L by omega,Nat.mul_le_mul_left L lp,lp]

theorem smallJan {c:ℕ} (lb:210≤L) (rp:24*L≤5*r) (cap:E≤2*L+5) (pe:p≤E)
    (c2:2*c≤r+5) (low:1+r*(p-g)≤D+c*p) (ml:m+(p-g)=L)
    (gp:g≤p) (hg:1≤g) (hm:1≤m) (few:m*g≤149):
    p*(E-p)+148<D:=by
  have base (q:ℕ) (val:q+2*g=p) : 24*L*q ≤ 10*D+25*p := by
    nlinarith only [Nat.mul_le_mul_right q rp,low,Nat.mul_le_mul_right p c2,
      congrArg (fun z=>r*z) (show 2*(p-g)=q+p by omega)]
  have pp:4*(p*(E-p))≤E*E:=by
    zify [pe]
    nlinarith only [sq_nonneg ((E:ℤ)-2*p)]
  by_cases ux:g=1
  · subst g
    rw [Nat.mul_one] at few
    have p0:56≤p:=by omega
    have aux:=base (p-2) (by omega)
    have v:=Nat.mul_le_mul_left L (show p=(p-2)+2 by omega).le
    have w:=Nat.mul_le_mul_left p (show E-p ≤ 2*L+5 by omega)
    nlinarith only [v,w,aux,Nat.mul_le_mul_left p lb,Nat.mul_le_mul_left L p0,lb,p0]
  by_cases uy:m=1
  · subst m
    rw [Nat.one_mul] at few
    have aux:=base (L-1-g) (by omega)
    have v:=Nat.mul_le_mul_left L (show E-p≤L-1-g+7 by omega)
    have w:=Nat.mul_le_mul_right (E-p) (show p≤2*L by omega)
    have f:=Nat.mul_le_mul_left L (show 54≤L-1-g by omega)
    nlinarith only [v,w,f,aux,show p≤2*L by omega,lb]
  have bound:m+g≤76:=by
    have v : 0≤((m:ℤ)-2)*(g-2) := mul_nonneg (by omega) (by omega)
    zify at few ⊢
    nlinarith only [few,v]
  have aux:=base (L-m-g) (by omega)
  have v:=Nat.mul_le_mul_left L (show L≤L-m-g+76 by omega)
  nlinarith only [v,aux,pp,Nat.mul_le_mul cap cap,Nat.mul_le_mul_left L lb,lb,cap,pe]

theorem marginJan {c:ℕ} (hb:205≤b) (lo:L≤d+1) (up:d≤L+5)
    (hl:L+2=7+b) (eq:E=L+d) (sum:r+E=7*b) (cost:c*E≤r*L) (hc:h+c=r)
    (hg:0<g) (gp:g≤p) (gd:g≤d) (pc:p≤c) (pe:p≤E) (room:p-g≤L)
    (high:1+h*p-r*g≤p*(d-g)):
    Margin p g (L-(p-g)) E (1+h*p-r*g) (37*(L+3-d)):=by
  have lp:210≤L:=by omega
  have low:1+r*(p-g)≤1+h*p-r*g+c*p:=by
    have t:=congrArg (fun x=>x*p) hc
    have y:=Nat.mul_le_mul_left r gp
    rw [Nat.mul_sub]
    simp only [add_mul] at t
    omega
  intro t H z th tp dz
  have pos:1≤L-(p-g):=by
    by_contra bad
    have pg:p-g=L:=by omega
    have y:=high.trans (Nat.mul_le_mul_right (d-g) pc)
    rw [pg] at low
    rw [show E=p+(d-g) by omega,Nat.mul_add] at cost
    omega
  by_cases enough:251≤(L-(p-g))*g
  · obtain ⟨k₁,k₂⟩:=pricesJan lp lo up eq (show r+E+35=7*L by omega)
    have less:=smallV719Frac eq (by omega) (by omega) (by omega) cost hg gp gd pc pe room low high
      (by decide:0<100) k₁ k₂
    rw [Nat.mul_assoc 401] at less
    have gain:=gain460jan lp (by omega) (show p=g+(p-g) by omega) (by omega) th tp dz
    rw [Nat.mul_assoc 460] at gain
    omega
  by_cases mid:150≤(L-(p-g))*g
  · obtain ⟨k₁,k₂⟩:=pricesJan lp lo up eq (show r+E+35=7*L by omega)
    have less:=smallV719Frac eq (by omega) (by omega) (by omega) cost hg gp gd pc pe room low high
      (by decide:0<100) k₁ k₂
    rw [Nat.mul_assoc 401] at less
    have gain:=gainMiddleJan lp (by omega) (show p=g+(p-g) by omega) (by omega) th tp dz hg pos mid (by omega)
    omega
  have cr:c≤r:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
    exact (Nat.mul_le_mul_left c (show L≤E by omega)).trans cost
  have c2:2*c≤r+5:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
    nlinarith only [Nat.mul_le_mul_left c (show 2*L≤E+1 by omega),cost,cr,show r≤5*L by omega]
  have :=smallJan lp (by omega) (by omega) pe c2 low (by omega) gp hg pos (by omega)
  omega

/-- Above 7b/3 the bound c ≤ 2L gives a different estimate for the same
    cost. Split only on m and the number of unused coordinates. -/
theorem edgeGainJan {t:ℕ} (lp:210≤L) (pc:p≤2*L)
    (pg:p=g+w) (ml:m+w=L) (th:t+h=20) (tp:t≤p) (dz:5*m≤z+2*h):
    14*m*g≤3*(h*(p-t)+z*g):=by
  have via (q R:Nat) (left:q*g≤R*(p-t))
      (right:R*(14*m)≤3*(q*h+R*z)) (pos:0<R):
      14*m*g≤3*(h*(p-t)+z*g):=by
    apply Nat.le_of_mul_le_mul_left _ pos
    have lc:=Nat.mul_le_mul_right h left
    have rc:=Nat.mul_le_mul_right g right
    nlinarith only [rc,Nat.mul_le_mul_left 3 lc]
  by_cases b1:120≤m
  · apply via 0 1 <;> omega
  by_cases b2:48≤m
  · apply via 6 5 <;> omega
  by_cases b3:27≤m
  · apply via 31 20 <;> omega
  by_cases b4:20≤m
  · apply via 42 25 <;> omega
  by_cases b5:16≤m
  · apply via 87 50 <;> omega
  by_cases b6:14≤m
  · apply via 177 100 <;> omega
  by_cases b7:13≤m
  · apply via 179 100 <;> omega
  by_cases b8:12≤m
  · apply via 9 5 <;> omega
  by_cases b9:10≤h
  · by_cases b10:9≤m
    · apply via 37 20 <;> omega
    apply via 28 15 <;> omega
  by_cases b11:6≤m
  · apply via 9 5 <;> omega
  by_cases b12:5≤m
  · apply via 11 6 <;> omega
  apply via 28 15 <;> omega

theorem edgeMarginJan {c:ℕ} (hb:205≤b) (edge:2*L<c+6 ∨ 3*E≤7*b+11) (above:7*b<3*E)
    (hl:L+2=7+b) (eq:E=L+d) (sum:r+E=7*b) (cost:c*E≤r*L) (hc:h+c=r)
    (hg:0<g) (gp:g≤p) (gd:g≤d) (pc:p≤c) (pe:p≤E) (room:p-g≤L)
    (high:1+h*p-r*g≤p*(d-g)):
    Margin p g (L-(p-g)) E (1+h*p-r*g) (37*(L+3-d)):=by
  have lp : 210≤L := by omega
  have low:1+r*(p-g)≤1+h*p-r*g+c*p:=by
    have t:=congrArg (fun x=>x*p) hc
    have y:=Nat.mul_le_mul_left r gp
    rw [Nat.mul_sub]
    simp only [add_mul] at t
    omega
  have cp : c ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<E by omega)
    nlinarith only [cost,Nat.mul_le_mul_right L (show r≤2*E by omega)]
  have ub : 3*E ≤ 7*b+11 := by
    rcases edge with edge|ub
    swap
    · exact ub
    have five := Nat.mul_le_mul_right E (show 2*L≤c+5 by omega)
    by_contra! bad
    have a : 12*L≤5*E := by
      nlinarith only [Nat.mul_le_mul_right L (show r+12≤2*E by omega),cost,five]
    have bnd : 3*E≤7*b+35 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
      nlinarith only [five,cost,congrArg (fun t => t*L) sum,show E≤7*L by omega]
    omega
  have k₁:3*(E*E)≤14*d*L:=by
    have top:3*E≤7*L:=by omega
    nlinarith only [Nat.mul_le_mul top top,Nat.mul_le_mul_left L (show 5*L≤4*d by omega),
      Nat.zero_le (L*L)]
  have k₂:3*(E*r)≤14*min d L*(r-E):=by
    rw [min_eq_right (show L≤d by omega)]
    nlinarith only [Nat.mul_le_mul_right (r-E) (show 6*E+48≤14*L by omega),
      Nat.mul_le_mul_left E (show r≤2*(r-E)+11 by omega),show 33*E≤48*(r-E) by omega]
  have less:=smallV719Frac eq (by omega) (by omega) (by omega) cost hg gp gd pc pe room low high
    (by decide:0<3) k₁ k₂
  intro t H z th tp dz
  have gain:=edgeGainJan lp (by omega) (show p=g+(p-g) by omega) (by omega) th tp dz
  omega

/-- Adapted from SharedBBSevenApply.lean, now at 205, under the same allocation identity. -/
theorem preparedJan (hb:205≤b) (lo:L≤d+1) (up:3*d<4*L)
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

theorem gridJan {c:ℕ} (hb:205≤b) (lo:L≤d+1) (up:3*d<4*L)
    (zone : d≤L+5 ∨ ((2*L<c+6 ∨ 3*E≤7*b+11) ∧ 7*b<3*E))
    (hl:L+2=7+b) (eq:E=L+d) (sum:r+E=7*b) (cost:c*E≤r*L)
    (T:SevenTests):GridSpan 7 b c r:=by
  classical
  have approx:=preparedJan hb lo (by omega) hl eq sum T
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
    rcases zone with z|⟨z,above⟩
    · exact marginJan hb lo z hl eq sum cost (h:=h) (Nat.sub_add_cancel cr)
        hg gp gd pc pe room high
    exact edgeMarginJan hb z above hl eq sum cost (h:=h) (Nat.sub_add_cancel cr)
      hg gp gd pc pe room high
  have cut:Margin p g (L-(p-g)) E (1+h*p-r*g) N:=by
    intro t H z th tp dz
    have q:=margin th tp dz
    omega
  let i:I:=⟨(⟨p,by omega⟩,⟨g,by omega⟩),gp,room,cut⟩
  exact exclude i F P con

theorem sevenJan {c:ℕ} (st:Strict 7 b c) (hb:205≤b)
    (low:2*b+9≤deficit 7 b c) (top:deficit 7 b c≤2*b+15) :
    GridSpan 7 b c (expected 7 b c):=by
  have hl : RectangularH3.L 7 b+2=7+b:=by unfold RectangularH3.L;omega
  have eq : deficit 7 b c = RectangularH3.L 7 b + (deficit 7 b c - RectangularH3.L 7 b) := by omega
  obtain ⟨sum,cost,_⟩ := Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  exact gridJan hb (by omega) (by omega) (.inl (by omega)) hl eq sum cost (tests7Of Cert.answerBB77001)

theorem sevenUpperJan {c:ℕ} (st:Strict 7 b c) (hb:205≤b)
    (edge:2*RectangularH3.L 7 b<c+6 ∨ 3*deficit 7 b c≤7*b+11) (above:7*b<3*deficit 7 b c)
    (cap:3*deficit 7 b c≤7*b+15) :
    GridSpan 7 b c (expected 7 b c):=by
  have hl : RectangularH3.L 7 b+2=7+b:=by unfold RectangularH3.L;omega
  have eq : deficit 7 b c = RectangularH3.L 7 b + (deficit 7 b c - RectangularH3.L 7 b) := by omega
  obtain ⟨sum,cost,_⟩ := Reduction980.volume (c:=c) st.first st.ordered₁ (by omega)
  exact gridJan hb (by omega) (by omega) (.inr ⟨edge,above⟩) hl eq sum cost (tests7Of Cert.answerBB77001)

#print axioms edgeMarginJan
#print axioms sevenUpperJan
#print axioms marginJan
#print axioms preparedJan
#print axioms sevenJan
end
end RectangularH3.SmallW.Raw.SharedBB


open RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
variable {a b c : ℕ}

/-- A complete direct grid on the former sevenEdge branch for b ≥ 205. -/
theorem sevenEdgeClosed (st : Strict a b c) (hb : 205≤b) (h : sevenEdge a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨rfl,_,_,edge,lo,hi|⟨_,above,cap⟩⟩ := h
  · exact SmallW.Raw.SharedBB.sevenJan st hb lo hi
  exact SmallW.Raw.SharedBB.sevenUpperJan st hb (.inl edge) above cap

/-- At a=7 there are also central points in the two new price intervals. -/
theorem sevenCentral (st : Strict 7 b c) (hb : 205≤b) (h : base 7 b c) :
    GridSpan 7 b c (expected 7 b c) ∨
      (2*b+16 ≤ deficit 7 b c ∧ 7*b+11 < 3*deficit 7 b c) := by
  have hp := project h
  obtain ⟨_,eq,sq,_,_⟩ := facts hp
  have hl : L 7 b+2=7+b := by unfold L; omega
  have old : after1315 S 7 b c := h.1.1.1
  have out := ((outside1315 old eq sq).2.2 rfl (by omega)).1
  by_cases hi : deficit 7 b c ≤ 2*b+15
  · exact .inl (SmallW.Raw.SharedBB.sevenJan st hb (by omega) hi)
  have above : 7*b < 3*deficit 7 b c := by
    by_contra! le
    exact (firstFacts hp).2.2.1
      (.inl (.inr (.inr (.inl ⟨rfl,.inl ⟨by omega,.inr ⟨by omega,le⟩⟩⟩))))
  by_cases cap : 3*deficit 7 b c ≤ 7*b+11
  · exact .inl (SmallW.Raw.SharedBB.sevenUpperJan st hb (.inr cap) above (by omega))
  exact .inr ⟨by omega,by omega⟩

def central21 (a b c : ℕ) : Prop :=
  central a b c ∧ (a=7 → 205≤b → 2*b+16≤deficit a b c ∧ 7*b+11 < 3*deficit a b c)

def finite21 (a b c : ℕ) : Prop :=
  finitePart a b c ∧ (a≤11 → b≤204) ∧ (a≠7 → a≤11 → b≤97)

theorem reduction21 (st : Strict a b c) (h : P a b c)
    (top : c = smallRankHigh0225 a b (expected a b c))
    (cap : deficit a b c ≤ 3*b) (edge : L a b+5 ≤ c) :
    GridSpan a b c (expected a b c) ∨
      (base a b c ∧ (central21 a b c ∨ finite21 a b c)) := by
  rcases alternatives st h top cap edge with g|⟨hp,rest⟩
  · exact .inl g
  by_cases cent : central a b c
  · by_cases hit : a=7 ∧ 205≤b
    · obtain ⟨rfl,big⟩ := hit
      rcases sevenCentral st big hp with g|hi
      · exact .inl g
      exact .inr ⟨hp,.inl ⟨cent,fun _ _ => hi⟩⟩
    exact .inr ⟨hp,.inl ⟨cent,fun a7 big => False.elim (hit ⟨a7,big⟩)⟩⟩
  have rem := rest.resolve_left cent
  have fin : finitePart a b c := ⟨rem,cent⟩
  rcases rem.2 with s|v|z
  · unfold short at s
    exact .inr ⟨hp,.inr ⟨fin,by omega,by omega⟩⟩
  · by_cases big : 205≤b
    · exact .inl (sevenEdgeClosed st big v)
    have := v.1
    exact .inr ⟨hp,.inr ⟨fin,by omega,by omega⟩⟩
  have big : 12≤a := z.1.1
  exact .inr ⟨hp,.inr ⟨fin,by omega,by omega⟩⟩

def solved21 (a b c : ℕ) : Prop :=
  (3500≤b ∨ (a≤11 ∧ 205≤b) ∨ (a≠7 ∧ a≤11 ∧ 98≤b)) ∧ ¬central21 a b c

theorem port21 : secondPort1113 (onBand (after1267 S) solved21) := by
  intro a b c st g cap edge _ _ _ _ _ _ _ _ _ _ _ _ _
  rcases reduction21 st g.1.1 g.2 cap edge with grid|⟨_,cent|fin⟩
  · exact grid
  · exact False.elim (g.1.2.2 cent)
  have := g.1.2.1
  have t := fin.1.1.1
  have u := fin.2.1
  have v := fin.2.2
  omega

theorem u2_iff21 :
    secondPort1113 (after1267 S) ↔
      secondPort1113 (onBand base central21) ∧ secondPort1113 (onBand base finite21) := by
  constructor
  · intro h
    exact ⟨fun st g => h st ⟨project g.1.1,g.2⟩,fun st g => h st ⟨project g.1.1,g.2⟩⟩
  rintro ⟨cent,fin⟩ a b c st g cap edge
  rcases reduction21 st g.1 g.2 cap edge with grid|⟨hp,centre|small⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  · exact cent st ⟨⟨hp,centre⟩,g.2⟩ cap edge
  exact fin st ⟨⟨hp,small⟩,g.2⟩ cap edge

#print axioms sevenEdgeClosed
#print axioms sevenCentral
#print axioms port21
#print axioms u2_iff21
end RectangularH3.U2Jan


open RectangularH3 RectangularH3.Reduction980 RectangularH3.PaperPencil Module
namespace RectangularH3.U2Jan
open GeminiU2
open Thm74Core
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 50000
noncomputable section
variable {a b c d r h E l k H p g : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Successive sums of the p-plane and the first n subspaces. -/
def spanStep (Q : Submodule ℂ W) (T : ℕ → Submodule ℂ W) : ℕ → Submodule ℂ W
  | 0 => Q
  | n+1 => spanStep Q T n ⊔ T n

theorem span_mem (Q : Submodule ℂ W) (T : ℕ → Submodule ℂ W) (n : ℕ) :
    Q ≤ spanStep Q T n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans ih le_sup_left

variable [FiniteDimensional ℂ W]

theorem spanDimension (Q : Submodule ℂ W) (T : ℕ → Submodule ℂ W)
    (dim : ∀ i, finrank ℂ (T i) ≤ H) (n : ℕ) :
    finrank ℂ (spanStep Q T n) ≤ finrank ℂ Q +
      sumRange (fun i => H - finrank ℂ (Q ⊓ T i : Submodule ℂ W)) n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have id := Submodule.finrank_sup_add_finrank_inf_eq (spanStep Q T n) (T n)
    have m := Submodule.finrank_mono (inf_le_inf_right (T n) (span_mem Q T n))
    have dn := dim n
    rw [spanStep,sumRange_succ]
    omega

def windows (Q : Submodule ℂ W) (T : ℕ → Submodule ℂ W) (b k : ℕ) : Prop :=
  ∀ m, m < b → spanStep Q (fun j => T ((m+j)%b)) k = ⊤

/-- From the true subspaces to the profile used in (26), without an
    assumption on the values of any of the intersection dimensions. -/
theorem profile (Q : Submodule ℂ W) (T : ℕ → Submodule ℂ W)
    (w : finrank ℂ W = E) (q : finrank ℂ Q = p) (dim : ∀ i, i < b → finrank ℂ (T i) ≤ H)
    (span : windows Q T b k) :
    CyclicSpanProfile b k H E p (fun i => finrank ℂ (Q ⊓ T i : Submodule ℂ W)) := by
  intro m mb
  have bound := spanDimension Q (fun j => T ((m+j)%b))
    (fun i => dim _ (Nat.mod_lt _ (show 0 < b by omega))) k
  rw [span m mb,finrank_top,w,q] at bound
  exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact bound)

/-- The exclusion predicted by §7.14 for every genuine family of subspaces
    spanning modulo Q. Q is allowed to differ from the original kernel plane. -/
def obstructs (b c E r d k H p g : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (Q : Submodule ℂ W) (T : ℕ → Submodule ℂ W),
    finrank ℂ W = E → finrank ℂ Q = p → (∀ i, i < b → finrank ℂ (T i) ≤ H) →
    windows Q T b k →
    p*(E-p) < (1+(r-c)*p-r*g) +
      sumRange (fun i => g*((H - finrank ℂ (Q ⊓ T i : Submodule ℂ W)) + g - d)) b

theorem obstruction_of_excess (ex : StrictVariableExcess b c E r d l k H)
    (pg : ValidPG c E d l p g) : obstructs b c E r d k H p g := by
  intro V _ _ _ Q T w q dim span
  exact ex p g pg _ (profile Q T w q dim span)

/-- Derive valid p and g, including the strict upper bound p < E, from a
    failure of GridSpan on the maximal rank locus of the actual kernel. -/
theorem actualObstruction (ha : 0<a) (hb : 0<b) (hr : 0<r)
    (sum : r+E=a*b) (hl : l+2=a+b) (eq : E=l+d) (dp : 0<d)
    (cost : c*E≤r*l) (ex : StrictVariableExcess b c E r d l k H)
    (bad : ¬GridSpan a b c r)
    {T : (SmallVVars a b r (r-c) → ℂ) → Prop} (gen : Contact.Generic T) :
    ∃ (u:SmallVVars a b r (r-c)→ℂ), ∃ F X p g,
      T u ∧ SmallVContact u F X p g ∧ ValidPG c E d l p g ∧
      obstructs b c E r d k H p g := by
  obtain ⟨cr,slack⟩ := F2Core.cost_to_he_ge_rd eq dp cost
  obtain ⟨u,F,X,p,g,tu,con,hg,gp,gd,pc,pe,room,high,_⟩ :=
    smallVContact ha hb hr (Nat.sub_add_cancel cr) sum hl eq bad gen
  have strict : p<E := by
    by_contra! z
    have same : g=d := by omega
    rw [same,show p=E by omega,Nat.sub_self,Nat.mul_zero] at high
    omega
  have pg : ValidPG c E d l p g := ⟨by omega,pc,strict,hg,by omega,gd,gp⟩
  exact ⟨u,F,X,p,g,tu,con,pg,obstruction_of_excess ex pg⟩

#print axioms profile
#print axioms actualObstruction
end
end RectangularH3.U2Jan


namespace RectangularH3.U2Jan
open GeminiU2
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
variable {a b c : ℕ}

/-- The p,g from an actual maximal-rank contact satisfy (26) and its
    consequence for all cyclic spanning families, on the original U2 scope. -/
theorem onPortObstruction (st : Strict a b c) (hp : P a b c)
    (cap : deficit a b c ≤ 3*b) (ha : 12≤a) (hb : 70≤b)
    (bad : ¬GridSpan a b c (expected a b c))
    {T : (SmallVVars a b (expected a b c) (expected a b c-c) → ℂ) → Prop}
    (gen : Contact.Generic T) :
    let E := deficit a b c
    let d := E-L a b
    let r := expected a b c
    ∃ (u:SmallVVars a b r (r-c)→ℂ), ∃ F X p g,
      T u ∧ SmallVContact u F X p g ∧ Thm74Core.ValidPG c E d (L a b) p g ∧
      obstructs b c E r d (F2Core.K74 a b E d) (F2Core.H74 a b d) p g := by
  obtain ⟨dp,eq,_,_,_⟩ := facts hp
  obtain ⟨sum,cost⟩ := volume st eq
  obtain ⟨_,_,_,_,_,_,ex⟩ := estimate st hp cap ha hb
  have hl : L a b+2=a+b := by unfold L; omega
  have hi := Nat.mul_le_mul_right b ha
  have hr : 0<expected a b c := by omega
  exact actualObstruction (by omega) (by omega) hr sum hl eq (by omega) cost ex bad gen

#print axioms onPortObstruction
end RectangularH3.U2Jan
