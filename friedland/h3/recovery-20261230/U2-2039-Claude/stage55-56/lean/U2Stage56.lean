import U2Stage55A
import U2Stage55B
import U2Stage55C
import U2Stage55D
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
variable {a b c d:ℕ}

theorem bridge56 (f:ℕ→Bool) (n:ℕ):Bare55.check54 f n=check54 f n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Bare55.check54,check54,ih]

theorem bare56 (a0 b0 n:ℕ):Bare55.run54 a0 b0 n=run54 a0 b0 n:=by
  unfold Bare55.run54 run54 Bare55.checkB54 checkB54
  simp only [bridge56]
  rfl

theorem small56 (st:Strict a b c) (h:base a b c) (ha:44≤a) (hb:b≤56)
    (cap:deficit a b c≤3*b) : GridSpan a b c (expected a b c):=by
  have ab:=st.ordered₁
  have bound:deficit a b c-L a b≤last54 a b:=by unfold last54 L;rw [if_pos (by omega)];omega
  by_cases u44:b<50
  · exact use54 st h ha (by omega) (by omega) bound certificate55_44
  by_cases u50:b<54
  · exact use54 st h ha (by omega) (by omega) bound certificate55_50
  by_cases u54:b<57
  · exact use54 st h ha (by omega) (by omega) bound certificate55_54
  omega

theorem lower56 (st:Strict a b c) (h:base a b c) (cap:deficit a b c≤3*b)
    (ha:12≤a) (hb:57≤b) (top:b≤96) : GridSpan a b c (expected a b c):=by
  have sm:3*(deficit a b c-L a b)<L a b:=by
    by_contra! le
    exact (firstFacts (project h)).2.2.2.2 (.inl ⟨ha,cap,.inl ⟨hb,le⟩⟩)
  have bound:deficit a b c-L a b≤last54 a b:=by
    unfold last54 L
    unfold L at sm
    rw [if_neg (by omega)]
    omega
  by_cases u57:b<59
  · exact use54 st h ha (by omega) (by omega) bound certificate55_57
  by_cases u59:b<61
  · exact use54 st h ha (by omega) (by omega) bound certificate55_59
  by_cases u61:b<63
  · exact use54 st h ha (by omega) (by omega) bound certificate55_61
  by_cases u63:b<65
  · exact use54 st h ha (by omega) (by omega) bound certificate55_63
  by_cases u65:b<67
  · exact use54 st h ha (by omega) (by omega) bound certificate55_65
  by_cases u67:b<69
  · exact use54 st h ha (by omega) (by omega) bound certificate55_67
  by_cases u69:b<71
  · exact use54 st h ha (by omega) (by omega) bound certificate55_69
  by_cases u71:b<73
  · exact use54 st h ha (by omega) (by omega) bound certificate55_71
  by_cases u73:b<75
  · exact use54 st h ha (by omega) (by omega) bound certificate55_73
  by_cases u75:b<77
  · exact use54 st h ha (by omega) (by omega) bound certificate55_75
  by_cases u77:b<78
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 77 1).symm.trans certificate55_77)
  by_cases u78:b<79
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 78 1).symm.trans certificate55_78)
  by_cases u79:b<80
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 79 1).symm.trans certificate55_79)
  by_cases u80:b<81
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 80 1).symm.trans certificate55_80)
  by_cases u81:b<82
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 81 1).symm.trans certificate55_81)
  by_cases u82:b<83
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 82 1).symm.trans certificate55_82)
  by_cases u83:b<84
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 83 1).symm.trans certificate55_83)
  by_cases u84:b<85
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 84 1).symm.trans certificate55_84)
  by_cases u85:b<86
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 85 1).symm.trans certificate55_85)
  by_cases u86:b<87
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 86 1).symm.trans certificate55_86)
  by_cases u87:b<88
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 87 1).symm.trans certificate55_87)
  by_cases u88:b<89
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 88 1).symm.trans certificate55_88)
  by_cases u89:b<90
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 89 1).symm.trans certificate55_89)
  by_cases u90:b<91
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 90 1).symm.trans certificate55_90)
  by_cases u91:b<92
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 91 1).symm.trans certificate55_91)
  by_cases u92:b<93
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 92 1).symm.trans certificate55_92)
  by_cases u93:b<94
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 93 1).symm.trans certificate55_93)
  by_cases u94:b<95
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 94 1).symm.trans certificate55_94)
  by_cases u95:b<96
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 95 1).symm.trans certificate55_95)
  by_cases u96:b<97
  · exact use54 st h ha (by omega) (by omega) bound ((bare56 12 96 1).symm.trans certificate55_96)
  omega

def finite56 (a b c:ℕ) : Prop := finite51 a b c ∧ (12≤a → a≤43 ∧ b≤56)

theorem reduce56 (st:Strict a b c) (h:base a b c) (old:finite51 a b c)
    (cap:deficit a b c≤3*b) (bad:¬GridSpan a b c (expected a b c)) : finite56 a b c := by
  refine ⟨old,fun ha=>?_⟩
  have hi:b≤96:=by
    by_contra! big
    exact bad (diagonal51 st h cap ha big (old.1.2 ha (by omega)).1)
  have ub:b≤56:=by
    by_contra! big
    exact bad (lower56 st h cap ha big hi)
  refine ⟨?_,ub⟩
  by_contra! h44
  exact bad (small56 st h h44 ub cap)

theorem finite_iff56 :
    secondPort1113 (onBand base finite51) ↔ secondPort1113 (onBand base finite56) := by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,g.1.2.1⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  exact h st ⟨⟨g.1.1,reduce56 st g.1.1 g.1.2 cap grid⟩,g.2⟩ cap edge

theorem target56 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central24) ∧ secondPort1113 (onBand base finite56) :=
  target51.trans (and_congr Iff.rfl finite_iff56)

#print axioms bare56
#print axioms small56
#print axioms lower56
#print axioms reduce56
#check target56
#print axioms target56
end RectangularH3.U2Jan
