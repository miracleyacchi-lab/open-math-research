import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1
import U2Wide
import MultiCentral
import MultiBand

namespace RectangularH3.U2Jan.PublishedSplit
open Endpoint
set_option Elab.async false
set_option maxHeartbeats 16000000
open RectangularH3 RectangularH3.U2Jan
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem first : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H1 := by
  intro a b c ha hab hbc htop r cond
  obtain ⟨lo,up,hb,edge,h⟩ := cond
  have cc : c=a+b-2+(c-(a+b-2)) := by omega
  change GridSpan a b c (expected a b c)
  rcases h with h|h|h
  · rcases h with ⟨big,l,u⟩|⟨big,l,u,w⟩
    · exact (congrArg (fun d => GridSpan a b d (expected a b d)) cc).mpr (Room.cone lo up big l u)
    · exact Compact.wideStrip lo up big l u cc w
  · obtain ⟨F,md,dt,pos,pay,wide,tall,short,low,space⟩ := h
    let D := 2*(r/a)-b
    have ok : Room.Conditions a b c (c-(a+b-2)) r (r/a) D F :=
      ⟨lo,up,hb,by omega,rfl,md,dt,pos,pay,wide,tall,short,low,space⟩
    exact Room.grid ok (Room.slack lo (Room.rank_eq lo).symm)
  · obtain ⟨D,F,x,bd,localData⟩ := h
    exact Compact.grid (a:=a) (b:=b) (c:=c) (r:=r) (D:=D) (F:=F) (x:=x)
      ⟨lo,up,bd,localData⟩


theorem finite_exact : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H2 ↔ Endpoint.H2 := Iff.rfl

def guard (a b c:ℕ) := Narrow.Left a b c ∧ MultiPlane.check a b c=false

theorem outside {a b c:ℕ} (h:guard a b c → Radial a b c (expected a b c)) :
    Radial a b c (expected a b c) := by
  apply equivalence.mpr
  apply Narrow.reduce
  intro n
  cases hit:MultiPlane.check a b c with
  | true => exact MultiPlane.sound hit
  | false => exact equivalence.mp (h ⟨n,hit⟩)

def residual3 : Prop :=
  ∀ a b c:ℕ, 4≤a→a≤b→b<c→c<(a-1)*(b-1)→
  (c=b+(a-3)→∀ d y t:ℕ, 26≤d→d%4=2→4*y+5*d=4*d*d+2→
  a=2*d+4→b≠2*d+y+2*t)→
  let r:= a*b*c ⌈/⌉ (a+b+c-2)
  (∀ w:ℕ, c<w→w<(a-1)*(b-1)→
  (w=b+(a-3)→∀ d y t:ℕ, 26≤d→d%4=2→4*y+5*d=4*d*d+2→
  a=2*d+4→b≠2*d+y+2*t)→
  a*b*w ⌈/⌉ (a+b+w-2) ≠ r)→
  a+b-2+5≤c→
  ¬(let L:= a+b-2
  let E:= a*b-r
  let d:= E-L
  5≤a∧a<18∧b≤(if 12≤a then 56 else if a=6 then 70 else if a=7 then 182 else 97)∧
  L≤E∧E≤3*b∧E<d*d∧
  c=min ((a-1)*(b-1)-1) (r*L/E)∧
  (a=7→96≤b→(E=2*b+9∧b≤182) ∨ (E=2*b+10∧b≤145) ∨ (E=2*b+11∧b≤108))∧
  ¬(a≤8∧41≤b∧c+6≤2*L∧(L+b≤E ∨ (a=5∧4*b+8<5*(E-L)))))→
  ¬(5≤a∧a≤8∧41≤b∧a+b-2+5≤c∧(
  (let t:= c-(a+b-2)
  let m:= r/a
  (6000≤b∧b≤20*t∧6*t≤b) ∨
  (2001≤b∧b≤7*t∧3*t+150≤b∧
  (a ∣ r ∨ a*(2*m-b+1)≤r*(a+b-2+c)-a*b*c))) ∨
  (let t:= c-(a+b-2)
  let m:= r/a
  let D:= 2*m-b
  ∃ F:ℕ, b+D=2*m∧2*D≤t∧1≤D∧
  (7*(2*b+t+4)+32)/8 + F*(2*D+2)<m*D∧3*(D+2)≤F∧
  2*(m+1)+(D+2)+5≤c∧c≤2*m+F∧a+2*(D+2)+m+1≤b∧
  F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1))) ∨
  (let nxt:Fin a→Fin a:= fun i => ⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
  let prev:Fin a→Fin a:= fun i => ⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
  let M:Fin a→ℕ:= fun i => (i.val+1)*r/a-i.val*r/a
  let h:Fin a→ℕ:= fun i => M i + M (nxt i) - b
  ∃ D F:ℕ, ∃ x:Fin a→ℕ, 2*D≤F∧∀ i,
  let j:= prev i
  let g:= nxt (nxt i)
  let n:= M g+M (prev g)
  let l:= c-n
  b+h i=M i+M (nxt i)∧h i≤D∧F+1≤x i∧x i+F≤M i∧
  a+2*D+M g≤b∧h i+5≤l∧h j+5≤l∧l+x i≤M i∧l+1≤x j∧
  F+(a+2*D)≤(F-2*D)*l∧(b-M g)*l+n+x i*h i≤r+M i*h i+x j*h j)))→
  guard a b c → Radial a b c r

theorem part3 : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H3 ↔ residual3 := by
  constructor
  · intro h a b c ha ab bc ht adm r last tall other unused _
    exact h a b c ha ab bc ht adm last tall other unused
  · intro h a b c ha ab bc ht adm r last tall other unused
    exact outside (h a b c ha ab bc ht adm last tall other unused)

def residual4 : Prop :=
  ∀ a b c : ℕ, 4≤a → a≤b → b<c → c<(a-1)*(b-1) →
    (c=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (∀ w : ℕ, c<w → w<(a-1)*(b-1) →
      (w=b+(a-3) → ∀ d y t : ℕ, 26≤d → d%4=2 → 4*y+5*d=4*d*d+2 →
      a=2*d+4 → b≠2*d+y+2*t) →
      a*b*w ⌈/⌉ (a+b+w-2) ≠ r) →
    c<a+b-2+5 →
    guard a b c → Radial a b c r

theorem part4 : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H4 ↔ residual4 := by
  constructor
  · intro h a b c ha ab bc ht adm r last short _
    exact h a b c ha ab bc ht adm last short
  · intro h a b c ha ab bc ht adm r last short
    exact outside (h a b c ha ab bc ht adm last short)

#print axioms first
#print axioms finite_exact
#print axioms part3
#print axioms part4
end RectangularH3.U2Jan.PublishedSplit
