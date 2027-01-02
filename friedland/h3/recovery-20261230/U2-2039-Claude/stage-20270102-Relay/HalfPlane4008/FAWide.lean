import FABy48
namespace RectangularH3.HalfBox
open RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 8000000
variable {a b r : ℕ}

def Pair (a b r:ℕ) := a=16 ∧ ((b=17 ∧ r=216) ∨ (b=18 ∧ r=232))

theorem last_pair (p:A a b r) (w:literalFiniteWindow0031 a b r) (q:Q193 a b r)
    (d:Half a b r) (miss:covered a b r=false) : Pair a b r := by
  have h:=limit12 p w q d miss
  have absent : ¬done1161 a b (smallRankHigh0225 a b r) := p.1.2
  simp only [twelve,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  all_goals
    exfalso
    apply absent
    exact .inl (.inr (.inl ⟨4,2,by decide +kernel⟩))

def pendingPair (S:Scope) : Scope :=
  fun a b r => S a b r ∧ (Half a b r → Pair a b r)

theorem FA_except_pair (S:Scope) (sub:∀ {a b r}, S a b r → A a b r) :
    Box193 S ↔ Box193 (pendingPair S) := by
  refine ⟨fun h a b r x => h a b r x.1,?_⟩
  intro h a b r x w q d t u v
  cases miss : covered a b r with
  | true => exact grid w miss
  | false => exact h a b r ⟨x,fun k=>last_pair (sub x) w q k miss⟩ w q d t u v

theorem finite1275_two : finite1275 ↔ Box193 (pendingPair A) ∧ Box193 (other B) :=
  and_congr (FA_except_pair A (fun h=>h)) (FB_residual B (fun h=>h))

#print axioms last_pair
#print axioms FA_except_pair
#print axioms finite1275_two
end RectangularH3.HalfBox
