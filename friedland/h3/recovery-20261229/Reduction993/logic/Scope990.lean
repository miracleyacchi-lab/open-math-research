import Root988
import Ceiling991
namespace RectangularH3.Reduction980
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 110000
variable {a b c : ℕ}

def shortSecond (a b c : ℕ) : Prop :=
  let e := deficit a b c
  let d := e-L a b
  let s := e%d
  5≤a → b<SmallDiff989.limit d ∧ (d≤31 → b<25000) ∧
    (4*a≤b → 100≤b → 10*d≤b → d*d≤e →
      2*a≤d+3 ∧ a-2≤s ∧ s+(a-2)≤d ∧ b<((d+3)/2)*((d+3)/2-2+d)*d)

theorem shortSecond_of_raw (p : Charge101.unmet Unified93.second a b c) : shortSecond a b c := by
  let e:=deficit a b c
  let d:=e-L a b
  let m:=e/d
  let s:=e%d
  have w : Checked49.two a b c := p.1.1.1.1.1
  have tight : Checked48.tightSecond a b c := w.1.1
  have border : ¬U2Sector40.borderCovered49 a b c := w.1.2
  have z : Checked47.left2 a b c := tight.1.1
  have old : Checked42.second a b c := z.1.1
  have unit : ¬U2Sector40.unitCovered47 a b c := z.2.1
  have basic : U2Sector40.residual40 a b c := old.1.1.1.2
  have edge : ¬U2Sector40.edge a b c := old.1.1.2
  have rim : ¬U2Sector40.covered42 a b c := fun h => old.1.2 (.inl h)
  have hd : 2≤d := basic.1
  intro ha
  have he : e+2=a+b+d := by unfold d L at *;omega
  have large : e<a*(a-2+d)*d := by
    by_contra! f
    exact rim ⟨ha,hd,.inl f⟩
  have all (hb:4*a≤b) (bb:100≤b) (dd:10*d≤b) (ee:d*d≤e) :
      2*a≤d+3 ∧ a-2≤s ∧ s+(a-2)≤d ∧ b<((d+3)/2)*((d+3)/2-2+d)*d := by
    have pos : 1<s := by
      by_contra! no
      apply edge
      refine ⟨ha,bb,hd,show 7*d≤b by omega,?_⟩
      by_cases h:s=0
      · exact .inl h
      · exact .inr ⟨show s≤a-3 by omega,.inl (show s=1 by omega)⟩
    obtain ⟨a0,_,u,v,g⟩ := SmallDiff989.narrow (s:=s) (m:=m) ha hb hd dd ee he rfl rfl pos large
      (fun h i j k => unit ⟨ha,h,.inr ⟨hd,i,j,k⟩⟩)
      (fun h i j k => border ⟨ha,h,i,j,k⟩)
      (fun h i j => rim ⟨ha,hd,.inr ⟨i,j,.inl h⟩⟩)
    exact ⟨a0,u,v,g⟩
  exact ⟨SmallDiff989.allWidths basic.2.2.1 hd he ha (fun i j k l=>(all i j k l).2.2.2),
    SmallDiff989.bounded basic.2.2.1 hd he (fun i j k l=>(all i j k l).2.2.2),all⟩

def lastThree : Prop :=
  RootPortSecond198 (fun a b c => thin (Charge101.unmet Unified93.second) a b c ∧ shortSecond a b c) ∧
  Box193 (beyond Unified109.finiteA) ∧ Box193 (beyond (Charge101.unmetBox Unified93.fb))

theorem reduce990 : Unified269.three979 ↔ lastThree := by
  refine reduce988.trans (and_congr ?_ Iff.rfl)
  constructor
  · intro g a b c st p
    exact g st ⟨p.1.1,p.2⟩
  · intro g a b c st p
    exact g st ⟨⟨p.1,shortSecond_of_raw p.1.1.1⟩,p.2⟩

theorem exact990 (h : H3Exact ↔ Unified269.residual) : H3Exact ↔ lastThree :=
  (Unified269.exact979 h).trans reduce990

#print axioms shortSecond_of_raw
#print axioms reduce990
#print axioms exact990
end RectangularH3.Reduction980
