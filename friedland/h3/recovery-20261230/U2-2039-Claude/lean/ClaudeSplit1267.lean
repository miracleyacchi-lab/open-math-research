import Cut1267
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Reduction980.ClaudeSplit
set_option Elab.async false

/-- Restriction of a scope by a condition on the first two sides. -/
def part (Q:ℕ → ℕ → Prop) (S:Scope) : Scope := fun a b c=> S a b c ∧ Q a b

/-- The port is monotone in its scope (the rank-top guard only restricts c). -/
theorem mono {P Q:Scope} (h:RootPortSecond198 P) (sub:∀ {a b c}, Q a b c → P a b c) :
    RootPortSecond198 Q:=
  fun st g=> h st ⟨sub g.1,g.2⟩

/-- Every format of `after1267 S` has first side at least 5 (`remaining1232`). -/
theorem five_le {S:Scope} {a b c:ℕ} (h:after1267 S a b c) : 5≤a:=h.1.1.1.1.1.1.2

/-- The five first-side blocks used for U2: a=5, a=6, a=7, 8≤a≤13, 14≤a. -/
def Block5 S := secondPort1113 (part (fun a _=>a=5) (after1267 S))
def Block6 S := secondPort1113 (part (fun a _=>a=6) (after1267 S))
def Block7 S := secondPort1113 (part (fun a _=>a=7) (after1267 S))
def Block8 S := secondPort1113 (part (fun a _=>8≤a ∧ a≤13) (after1267 S))
def Block14 S := secondPort1113 (part (fun a _=>14≤a) (after1267 S))

/-- Exhaustiveness of the split by the first side. -/
theorem split (S:Scope) :
    secondPort1113 (after1267 S) ↔ Block5 S ∧ Block6 S ∧ Block7 S ∧ Block8 S ∧ Block14 S:=by
  constructor
  · intro h
    exact ⟨mono h (fun g=>g.1),mono h (fun g=>g.1),mono h (fun g=>g.1),mono h (fun g=>g.1),
      mono h (fun g=>g.1)⟩
  · rintro ⟨h5,h6,h7,h8,h14⟩
    intro a b c st g
    have ha:=five_le g.1
    by_cases x5:a=5
    · exact h5 st ⟨⟨g.1,x5⟩,g.2⟩
    by_cases x6:a=6
    · exact h6 st ⟨⟨g.1,x6⟩,g.2⟩
    by_cases x7:a=7
    · exact h7 st ⟨⟨g.1,x7⟩,g.2⟩
    by_cases x8:a≤13
    · exact h8 st ⟨⟨g.1,by omega,x8⟩,g.2⟩
    exact h14 st ⟨⟨g.1,by omega⟩,g.2⟩

/-- Further split of any block by the second side at 25000. -/
theorem splitB (P:Scope) :
    secondPort1113 P ↔ secondPort1113 (part (fun _ b=>b<25000) P) ∧
      secondPort1113 (part (fun _ b=>25000≤b) P):=by
  constructor
  · intro h; exact ⟨mono h (fun g=>g.1),mono h (fun g=>g.1)⟩
  · rintro ⟨h1,h2⟩ a b c st g
    by_cases x:b<25000
    · exact h1 st ⟨⟨g.1,x⟩,g.2⟩
    exact h2 st ⟨⟨g.1,by omega⟩,g.2⟩

#print axioms mono
#print axioms five_le
#print axioms split
#print axioms splitB
end RectangularH3.Reduction980.ClaudeSplit
