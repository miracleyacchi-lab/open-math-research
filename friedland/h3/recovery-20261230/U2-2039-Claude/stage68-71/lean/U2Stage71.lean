import U2Stage70
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 50000
variable {a b c:ℕ}

def large71 (a b c:ℕ):Prop:=
  large60 a b c ∧
  (a=7 → 57≤b → 5*b<2*deficit a b c ∧ (68≤b → 129*b<50*deficit a b c) ∧
    (97≤b → 129*b+200<50*deficit a b c)) ∧
  (a=8 → 57≤b → 45*b+96<16*deficit a b c) ∧
  (7≤a → 57≤b → let e:=deficit a b c; let r:=expected a b c; let l:=L a b
    3*b≤e+4 ∨ ¬Short69 l e ∨ r*(e-l)<e*e ∨ (5*l<2*e ∧ (r-e)*(4*l-e)<e*l))

def finite71 (a b c:ℕ):Prop:=
  finite60 a b c ∧ (a=7→96≤b→b≤204 ∧ 2*b+9≤deficit a b c ∧ deficit a b c≤2*b+15) ∧
    (a=8→57≤b→deficit a b c<2*L a b ∨ 45*b+96<16*deficit a b c)

theorem largeStep71 (st:Strict a b c) (old:large60 a b c)
    (bad:¬GridSpan a b c (expected a b c)):large71 a b c:=by
  obtain ⟨ha,aa,_,lc,_,_,_⟩:=old.1.1.1
  have high:=old.2
  have hl:L a b+2=a+b:=by unfold L;omega
  refine ⟨old,?_,?_,?_⟩
  · rintro rfl hb
    have no:¬Seven70 b (deficit 7 b c):=fun q=>bad (seven70 st hb (by omega) (by omega) q)
    unfold Seven70 at no
    omega
  · rintro rfl hb
    by_contra! hi
    exact bad (eight70 st hb (by omega) (by omega) hi)
  intro ge hb
  dsimp only
  by_contra! miss
  obtain ⟨top,sz,right,un⟩:=miss
  have lo:2*L a b≤deficit a b c:=by
    have :=Nat.mul_le_mul_right b ge
    omega
  exact bad (grid69 st ge aa hb (by omega) lo top (by rintro rfl;omega)
    sz (by omega) right)

theorem finiteStep71 (st:Strict a b c) (old:finite60 a b c)
    (edge:L a b+5≤c) (bad:¬GridSpan a b c (expected a b c)):finite71 a b c:=by
  refine ⟨old,?_,?_⟩
  · rintro rfl hb
    rcases old with f|corner
    · have range:bounded 7 b c:=f.1.1.1.1.1
      have bi:b≤204:=by have:=f.1.2;omega
      rcases range.2 with s|v|diag
      · unfold short at s;omega
      · refine ⟨bi,v.2.2.2.2.1,?_⟩
        rcases v.2.2.2.2.2 with sm|⟨_,above,cap⟩
        · exact sm
        exact (bad (seven70 st (by omega) (by omega) (by omega) (.inl (by omega)))).elim
      have ht:12≤7:=diag.1.1
      omega
    rcases corner.2.2 with t|t
    · exact ⟨t.2.1,t.2.2.2 hb,t.2.2.1 (by omega)⟩
    omega
  rintro rfl hb
  by_contra! hi
  exact bad (eight70 st hb (by omega) hi.1 hi.2)

theorem step71 {B B':Scope} (old:∀a b c,B' a b c→B a b c)
    (reduce:∀{a b c},Strict a b c→B a b c→L a b+5≤c→
      (¬GridSpan a b c (expected a b c))→B' a b c):
    secondPort1113 (onBand base B) ↔ secondPort1113 (onBand base B'):=by
  constructor
  · intro h a b c st g
    exact h st ⟨⟨g.1.1,old _ _ _ g.1.2⟩,g.2⟩
  intro h a b c st g cap edge
  by_cases grid:GridSpan a b c (expected a b c)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  exact h st ⟨⟨g.1.1,reduce st g.1.2 edge grid⟩,g.2⟩ cap edge

theorem target71 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base large71) ∧ secondPort1113 (onBand base finite71):=by
  exact target60.trans (and_congr
    (step71 (fun _ _ _ h=>h.1) (fun st old _=>largeStep71 st old))
    (step71 (fun _ _ _ h=>h.1) finiteStep71))
#print axioms largeStep71
#print axioms finiteStep71
#check target71
#print axioms target71
end RectangularH3.U2Jan
