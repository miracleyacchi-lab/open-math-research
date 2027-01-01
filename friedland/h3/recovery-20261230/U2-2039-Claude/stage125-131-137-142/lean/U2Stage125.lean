import U2Stage123
import U2Bare130
import U2Batch124
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
open Num120
theorem read124 (h:(a,b,c,r)∈registers124):GridSpan a b c r:=by
  obtain ⟨u,ok⟩:=readNum124 h
  exact verify123 ok
theorem end124:GridSpan 8 40 80 (expected 8 40 80):=verify123 hit375
#print axioms read124
#print axioms end124
def misses124 (a b c:ℕ):Prop:=(a,b,c,expected a b c)∉registers124

theorem trim125 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔
    secondPort1113 (onBand base (fun a b c=>B a b c ∧ misses124 a b c)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:(a,b,c,expected a b c)∈registers124
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact read124 ok
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

def finite125 (a b c:ℕ):Prop:=finite76 a b c ∧ misses124 a b c
def rest125 (a b c:ℕ):Prop:=rest112 a b c ∧ misses124 a b c

theorem target125 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base rest125) ∧ secondPort1113 (onBand base finite125):=
  target112.trans (and_congr (trim125 rest112) (trim125 finite76))

#check target125
#print axioms target125
def near131 (a b c:ℕ):Prop:=
  (a=5 ∨ a=6) ∧ (c-L a b)*(3*(c-L a b)+25)<L a b

theorem grid131 (st:Strict a b c) (p:P a b c) (edge:L a b+5≤c)
    (hard:CurrentP71.hard a b c (expected a b c)) (near:near131 a b c):
    GridSpan a b c (expected a b c):=by
  obtain ⟨ha,small⟩:=near
  obtain ⟨hd,eq,_,_,_⟩:=facts p
  have a4:=st.first
  have ab:=st.ordered₁
  have ll:L a b+2=a+b:=by unfold L;omega
  obtain ⟨vol,cost,option⟩:=Reduction980.volume (c:=c) a4 ab (by omega)
  have paid:deficit a b c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    rw [Nat.mul_comm (deficit a b c) (L a b)]
    exact (Nat.mul_le_mul_right _ (show L a b≤c by omega)).trans cost
  have mod0:0<expected a b c%a:=by
    by_contra! no
    have dv:a∣expected a b c:=Nat.dvd_of_mod_eq_zero (by omega)
    have de:a∣deficit a b c:=by
      unfold deficit
      exact Nat.dvd_sub (dvd_mul_right a b) dv
    exact hard (.inl (Nat.mod_eq_zero_of_dvd de))
  have tc:L a b+(c-L a b)=c:=by omega
  have fee:expected a b c*L a b<c*deficit a b c+2*L a b+(c-L a b):=by
    rw [←vol,Nat.add_mul,Nat.add_mul (deficit a b c) 1,Nat.one_mul,
      Nat.mul_add,Nat.mul_comm (deficit a b c) c] at option
    omega
  have cert:=test130 ha ll (t:=c-L a b) (by omega) vol paid (by rw [tc];exact cost)
    (by rw [tc];exact fee) small mod0
  rw [tc] at cert
  exact verify123 cert

theorem closed131 : secondPort1113 (onBand (after1267 S) near131):=by
  intro a b c st h _ edge _ _ _ _ _ _ _ _ _ _ _ _ hard
  exact grid131 st h.1.1 edge hard h.1.2

theorem del131 (B:ℕ→ℕ→ℕ→Prop):
    secondPort1113 (onBand base B) ↔
    secondPort1113 (onBand base (fun a b c=>B a b c ∧ ¬near131 a b c)):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g
  by_cases ok:near131 a b c
  · exact closed131 st ⟨⟨project g.1.1,ok⟩,g.2⟩
  exact h st ⟨⟨g.1.1,g.1.2,ok⟩,g.2⟩

def finite131 (a b c:ℕ):Prop:=finite125 a b c ∧ ¬near131 a b c
def rest131 (a b c:ℕ):Prop:=rest125 a b c ∧ ¬near131 a b c

theorem target131 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base rest131) ∧ secondPort1113 (onBand base finite131):=
  target125.trans (and_congr (del131 rest125) (del131 finite125))

#check closed131
#print axioms grid131
#print axioms closed131
#check target131
#print axioms target131
end
end RectangularH3.U2Jan

