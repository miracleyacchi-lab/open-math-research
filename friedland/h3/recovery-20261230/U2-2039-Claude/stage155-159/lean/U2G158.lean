import U2G156
import U2Table157
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 72000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
variable {d:Nat}

theorem select158 (st:Strict a b c) (h:base a b c) (hb:b≤56) (cap:deficit a b c≤3*b)
    {f:Nat→Nat→Bool} (tab:Bare55.search157 a f=true):
    GridSpan a b c (expected a b c) ∨ f b (deficit a b c-L a b)=true:=by
  have ab:=st.ordered₁
  obtain ⟨hd,eq,sq,_,_⟩:=facts (project h)
  have eq':a+b-2+(deficit a b c-L a b)=deficit a b c:=eq.symm
  unfold Bare55.search157 at tab
  simp only [bridge56] at tab
  have q:=read54 tab (i:=b-a) (by omega)
  rw [Nat.add_sub_of_le ab] at q
  have hit:=read54 q (i:=deficit a b c-L a b) (by omega)
  rw [Bool.or_eq_true] at hit
  refine hit.imp_left ?_
  intro hit
  simp only [Bare55.plain157,Bare55.checkD54,Bool.or_eq_true,decide_eq_true_eq] at hit
  have vol:=(volume st eq).1
  have rb:a*b-deficit a b c=expected a b c:=by omega
  rw [eq',rb] at hit
  rcases hit with ((bad|yes)|reg)|alt
  · exact (not_le.mpr sq bad).elim
  · exact pass53 st h eq hd yes
  · have hs: S a b c:=(firstFacts (project h)).1
    have tail:tail1075 U2Sector40.region1086 a b c:=hs.1.1.1.1.1
    exact (tail.2.2 (.inl (.inl (.inr (.inr (.inl reg)))))).elim
  exact justified53 st eq hd alt

theorem rank158 (st:Strict a b c) (h:base a b c)
    (top:c=smallRankHigh0225 a b (expected a b c))
    (e:deficit a b c-L a b=d):
    c=smallRankHigh0225 a b (a*b-(L a b+d)):=by
  obtain ⟨_,eq,_,_,_⟩:=facts (project h)
  have vol:=(volume st eq).1
  rw [show a*b-(L a b+d)=expected a b c by omega]
  exact top

theorem below158 (st:Strict a b c) (h:P a b c) (ha:12≤a)
    (top:c=smallRankHigh0225 a b (expected a b c)) (cap:deficit a b c≤3*b)
    (edge:L a b+5≤c):GridSpan a b c (expected a b c) ∨ (base a b c ∧ b≤56):=by
  rcases reduction21 st h top cap edge with grid|⟨base',cent|fin⟩
  · exact .inl grid
  · have t:a≤8:=cent.1.2.1
    omega
  by_cases high:97≤b
  · exact .inl (diagonal51 st base' cap ha high
      ((reduceFinite st base' fin).2 ha (by omega)).1)
  by_cases mid:57≤b
  · exact .inl (lower56 st base' cap ha mid (by omega))
  exact .inr ⟨base',by omega⟩

#print axioms select158
#print axioms below158
end
end RectangularH3.U2Jan
