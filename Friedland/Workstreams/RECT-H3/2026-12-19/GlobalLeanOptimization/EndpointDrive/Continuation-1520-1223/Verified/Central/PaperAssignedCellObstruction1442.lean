import PaperAssignedCellChart1442
import SharedSpineSchubertEliminateLight1159
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RectangularH3.PaperPencil
open Matrix MvPolynomial RectangularH3.SharedSpine

abbrev PaperCellVars1442 (I J U E H Z G W D Q : Type) :=
  (Z×H) ⊕ ((I×W×G) ⊕ (((I×J)×(Z⊕W)) ⊕ ((U×E) ⊕ (D×Q))))
abbrev PaperCellOutput1442 (I J U E H D : Type) :=
  (((I×J)⊕U)×E) ⊕ (D×(H→E))
abbrev PaperCellCharts1442 (I E H Z G W Q : Type) :=
  (H⊕Z≃E) × ((I→G⊕W≃H) × (Unit⊕Q≃(H→E)))

variable {K : Type}
variable {I J U E H Z G W D Q : Type}
variable [Fintype Z] [Fintype W] [Fintype H] [DecidableEq H] [Fintype Q]

section
variable [CommRing K]

/-- The exact same physical assigned-cell record and independent
Plücker hyperplane coefficient record, in a single polynomial chart. -/
def paperCellRecordChart1442 (ch : PaperCellCharts1442 I E H Z G W Q)
    (v : PaperCellVars1442 I J U E H Z G W D Q→K) :
    PaperCellOutput1442 I J U E H D→K := fun t =>
  let B z h := v (.inl (z,h))
  match t with
  | .inl (.inl ij,x) =>
      paperCellChart1442 ch.1 (ch.2.1 ij.1) B
        (fun w g=>v (.inr (.inl (ij.1,w,g))))
        (fun u=>v (.inr (.inr (.inl (ij,u))))) x
  | .inl (.inr u,x) => v (.inr (.inr (.inr (.inl (u,x)))))
  | .inr (d,s) => paperLambdaChart1442 ch.1 B ch.2.2
      (fun q=>v (.inr (.inr (.inr (.inr (d,q)))))) s

theorem paperCellRecordChart_eval1442
    (ch : PaperCellCharts1442 I E H Z G W Q)
    (v : PaperCellVars1442 I J U E H Z G W D Q→K)
    (t : PaperCellOutput1442 I J U E H D) :
    eval v (paperCellRecordChart1442 ch
      (fun i=>X i : PaperCellVars1442 I J U E H Z G W D Q→MvPolynomial _ K) t) =
      paperCellRecordChart1442 ch v t := by
  rcases t with ⟨(ij|u),x⟩|⟨d,s⟩
  · simp only [paperCellRecordChart1442,paperCellChart_eval1442,eval_X]
  · simp only [paperCellRecordChart1442,eval_X]
  · simp only [paperCellRecordChart1442,paperLambdaChart_eval1442,eval_X]

end

variable [Field K]
variable [Fintype I] [Fintype J] [Fintype U] [Fintype E] [Fintype G] [Fintype D]

/-- V24 (32), shared-cell branch: an actual coefficient record on
k disjoint assigned groups of j cells plus all unassigned cells
and D0 linear forms on Plucker coordinates.  Every assigned cell
is charged once.  This counts exactly the original record dimension
release, not duplicated per-owner variables. -/
theorem paper_assigned_cell_chart_obstruction1442
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z)
    (hH : Fintype.card H=Fintype.card G+Fintype.card W)
    (hQ : Fintype.card (H→E)=1+Fintype.card Q)
    (hbad : Fintype.card H*Fintype.card Z+
        Fintype.card I*Fintype.card W*Fintype.card G <
      Fintype.card D+Fintype.card I*Fintype.card J*Fintype.card G) :
    ∃ P : MvPolynomial (PaperCellOutput1442 I J U E H D) K, P≠0 ∧
      ∀ (A : (I×J)⊕U→E→K) (lam : D→(H→E)→K),
      (∃ (ch : PaperCellCharts1442 I E H Z G W Q) (B : Z→H→K) (C : I→W→G→K),
        ch.2.2 (.inl ())=(fun h=>ch.1 (.inl h)) ∧
        (∀ i j g,paperCellTest1442 ch.1 (ch.2.1 i) B (C i) (A (.inl (i,j))) g=0) ∧
        (∀ d,∑ s,lam d s*paperGraphMinor1442 ch.1 B s=0)) →
      eval (Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2)) P=0 := by
  classical
  let S := PaperCellVars1442 I J U E H Z G W D Q
  let T := PaperCellOutput1442 I J U E H D
  let Ch := PaperCellCharts1442 I E H Z G W Q
  have hc : Fintype.card S < Fintype.card T := by
    let k := Fintype.card I
    let j := Fintype.card J
    let u := Fintype.card U
    let e := Fintype.card E
    let p := Fintype.card H
    let z := Fintype.card Z
    let g := Fintype.card G
    let w := Fintype.card W
    let d := Fintype.card D
    let q := Fintype.card Q
    change e=p+z at hE
    change p=g+w at hH
    change Fintype.card (H→E)=1+q at hQ
    change p*z+k*w*g<d+k*j*g at hbad
    simp only [S,T,PaperCellVars1442,PaperCellOutput1442,Fintype.card_sum,Fintype.card_prod]
    change z*p+(k*(w*g)+((k*j)*(z+w)+(u*e+d*q))) <
      (k*j+u)*e+d*Fintype.card (H→E)
    rw [hQ,hE,hH] at *
    nlinarith only [hbad]
  let F (ch : Ch) (t : T) : MvPolynomial S K :=
    paperCellRecordChart1442 ch X t
  obtain ⟨P,hP,hvan⟩ := finite_polynomial_images_proper_monomial_count (fun (_ : Ch)=>hc) F
  refine ⟨P,hP,?_⟩
  intro A lam hex
  obtain ⟨ch,B,C,hpivot,hcell,hLam⟩ := hex
  let v : S→K := Sum.elim (fun t=>B t.1 t.2) <|
    Sum.elim (fun t=>C t.1 t.2.1 t.2.2) <|
    Sum.elim (fun t=>match t.2 with
      | .inl z => A (.inl t.1) (ch.1 (.inr z))
      | .inr w => A (.inl t.1) (ch.1 (.inl (ch.2.1 t.1.1 (.inr w))))) <|
    Sum.elim (fun t=>A (.inr t.1) t.2) (fun t=>lam t.1 (ch.2.2 (.inr t.2)))
  have hv : (fun t=>eval v (F ch t))=Sum.elim (fun t=>A t.1 t.2) (fun t=>lam t.1 t.2) := by
    funext t
    rw [show eval v (F ch t)=paperCellRecordChart1442 ch v t from
      paperCellRecordChart_eval1442 ch v t]
    rcases t with ⟨(⟨i,j⟩|u),x⟩|⟨d,s⟩
    · have hu : (fun u : Z⊕W => v (.inr (.inr (.inl ((i,j),u))))) =
          Sum.elim (fun z=>A (.inl (i,j)) (ch.1 (.inr z)))
            (fun w=>A (.inl (i,j)) (ch.1 (.inl (ch.2.1 i (.inr w))))) := by
        funext u
        cases u <;> rfl
      change paperCellChart1442 ch.1 (ch.2.1 i) B (C i)
        (fun u => v (.inr (.inr (.inl ((i,j),u))))) x=A (.inl (i,j)) x
      rw [hu]
      have hread := paperCellChart_read1442 ch.1 (ch.2.1 i) B (C i) (A (.inl (i,j))) (hcell i j)
      exact congrFun hread x
    · rfl
    · change paperLambdaChart1442 ch.1 B ch.2.2 (fun q=>lam d (ch.2.2 (.inr q))) s=lam d s
      exact congrFun (paperLambdaChart_read1442 ch.1 B ch.2.2 hpivot (lam d) (hLam d)) s
  rw [←hv]
  exact hvan ch v

#print axioms paperCellRecordChart_eval1442
#print axioms paper_assigned_cell_chart_obstruction1442
end RectangularH3.PaperPencil
