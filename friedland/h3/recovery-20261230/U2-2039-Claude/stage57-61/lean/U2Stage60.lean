import U2Stage56
import U2Cycle59
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 50000
variable {a b c:ℕ}

def large60 (a b c:ℕ):Prop:=
  central24 a b c ∧ a*b≤3*deficit a b c

def corner60 (a b c:ℕ):Prop:=
  central24 a b c ∧ 3*deficit a b c<a*b ∧
    ((a=7 ∧ b≤204 ∧ (57≤b→deficit a b c≤2*b+15) ∧ (96≤b→2*b+9≤deficit a b c)) ∨
     (a=8 ∧ b≤56))

def finite60 (a b c:ℕ):Prop:=finite56 a b c ∨ corner60 a b c

theorem scale60 (st:Strict a b c) (h:base a b c) (band:large60 a b c):
    3≤a ∧ 0<c ∧ a*b≤2*expected a b c ∧ 3*expected a b c≤a*(2*b):=by
  have small:=band.2
  have lc:=band.1.1.1.2.2.2.1
  obtain ⟨_,eq,_,_,_⟩:=facts (project h)
  obtain ⟨vol,cost⟩:=volume st eq
  have ha:=st.first
  have ll:0<L a b:=by unfold L;omega
  have low:deficit a b c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right _ ll
    rw [Nat.mul_comm (deficit a b c) (L a b)]
    exact (Nat.mul_le_mul_right _ (show L a b≤c by omega)).trans cost
  rw [show a*(2*b)=2*(a*b) by ring]
  omega

theorem split60 (st:Strict a b c) (h:base a b c) (old:central24 a b c)
    (bad:¬GridSpan a b c (expected a b c)):large60 a b c ∨ corner60 a b c:=by
  by_cases up:a*b≤3*deficit a b c
  · exact .inl ⟨old,up⟩
  refine .inr ⟨old,by omega,?_⟩
  obtain ⟨ha,aa,hb,lc,_,cap,lo⟩:=old.1.1
  have ll:L a b+2=a+b:=by unfold L;omega
  rcases (show a=5 ∨ a=6 ∨ a=7 ∨ a=8 by omega) with rfl|rfl|rfl|rfl
  · omega
  · omega
  · left
    refine ⟨rfl,?_,?_,?_⟩
    · by_contra! high
      have :=(old.1.2 rfl high).2
      omega
    · intro v
      by_contra! big
      exact bad (SmallWClipped.upperSeven st v (by omega) big (by omega))
    intro v
    obtain ⟨_,eq,sq,_,_⟩:=facts (project h)
    have earlier:after1315 S 7 b c:=h.1.1.1
    have out:=((outside1315 earlier eq sq).2.2 rfl v).1
    omega
  right
  refine ⟨rfl,?_⟩
  by_contra! high
  have le:4*L 8 b≤3*deficit 8 b c:=by omega
  exact bad (SmallWClipped.integrated st (by omega) (by omega) high (by omega) le cap (fun _=>by omega))

theorem target60 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base large60) ∧ secondPort1113 (onBand base finite60):=by
  rw [target56]
  constructor
  · rintro ⟨h,t⟩
    constructor
    · intro a b c st g
      exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
    intro a b c st g
    rcases g.1.2 with z|z
    · exact t st ⟨⟨g.1.1,z⟩,g.2⟩
    exact h st ⟨⟨g.1.1,z.1⟩,g.2⟩
  rintro ⟨h,t⟩
  constructor
  · intro a b c st g
    by_cases ok:GridSpan a b c (expected a b c)
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ok
    rcases split60 st g.1.1 g.1.2 ok with z|z
    · exact h st ⟨⟨g.1.1,z⟩,g.2⟩
    exact t st ⟨⟨g.1.1,.inr z⟩,g.2⟩
  intro a b c st g
  exact t st ⟨⟨g.1.1,.inl g.1.2⟩,g.2⟩
#print axioms scale60
#print axioms split60
#check target60
#print axioms target60
end RectangularH3.U2Jan
