import U2Stage159
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 72000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
variable {d w:Nat}

theorem colour160 (eq:deficit a b c=L a b+d)
    (hb:d+1≤b) (cr:c≤expected a b c)
    (need:expected a b c≤(expected a b c-c)*w)
    (hit:AxisGraph.canonicalEmptySlot2135 a b d w 1):
    arbitraryColourPlanHit2135 a b c:=by
  refine ⟨d,expected a b c-c,fun _=>w,fun _=>1,hb,eq,?_,?_,fun _=>hit⟩
  · simpa using need
  simp [Nat.sub_add_cancel cr]

local instance dec160 (a b e j:Nat):Decidable (Hall19.Feasible a b e j):=by unfold Hall19.Feasible;infer_instance

def testBank160 (a b c:Nat):Bool:=
  let r:=expected a b c
  let e:=deficit a b c
  let l:=L a b
  decide (7≤a ∧ 5<a ∧ Hall19.Feasible a b e 4 ∧
    (3≤4+1 ∧ 4+1≤a ∧ 2*4≤b ∧ l<c ∧ l≤e ∧ e+(4+1+1)≤r ∧ e≤(4+1)*(l-(4+1)+1))) &&
    tests157 a b c r 5

def exclude160 (a b d:Nat):Bool:=
  testBank160 a b (smallRankHigh0225 a b (a*b-(L a b+d)))

theorem select160 (st:Strict a b c) (h:base a b c) (hb:b≤56)
    (top:c=smallRankHigh0225 a b (expected a b c)) (cap:deficit a b c≤3*b)
    {f:Nat→Nat→Bool}
    (tab:Bare55.search157 a (fun b d=>exclude160 a b d || f b d)=true):
    GridSpan a b c (expected a b c) ∨ f b (deficit a b c-L a b)=true:=by
  rcases select158 st h hb cap tab with grid|yes
  · exact .inl grid
  rw [Bool.or_eq_true] at yes
  rcases yes with v|t
  · unfold exclude160 at v
    rw [←rank158 st h top rfl] at v
    simp only [testBank160,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨ha,hj,fit,lo⟩,ok⟩:=v
    exact (via157 (j:=4) h ha hj (hall_iff.mp fit) lo ok).elim
  exact .inr t

def Reached (a:Nat):Prop:=secondPort1113 (onBand (after1267 S) (fun i _ _=>i=a))
def Above (a:Nat):Prop:=secondPort1113 (onBand (after1267 S) (fun i _ _=>a ≤ i))

theorem advance160 (low:Reached a) (upper:Above (a+1)):Above a:=by
  intro i b c st h
  by_cases hi:i=a
  · exact low st ⟨⟨h.1.1,hi⟩,h.2⟩
  have u:a ≤ i:=h.1.2
  exact upper st ⟨⟨h.1.1,by omega⟩,h.2⟩

def cut160 (m:Nat) (a b c:Nat):Prop:=finite159 a b c ∧ a<m
theorem from160 (m:Nat) (up:Above m):
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base rest142) ∧ secondPort1113 (onBand base (cut160 m)):=by
  refine target159.trans (and_congr Iff.rfl ?_)
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases lt:a<m
  · exact h st ⟨⟨g.1.1,g.1.2,lt⟩,g.2⟩
  exact up st ⟨⟨project g.1.1,by omega⟩,g.2⟩

#print axioms select160
#print axioms from160
end
end RectangularH3.U2Jan
