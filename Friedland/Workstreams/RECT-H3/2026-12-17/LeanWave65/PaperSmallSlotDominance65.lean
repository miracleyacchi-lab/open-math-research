import PaperSmallSlotGuard65
import PaperDominance57
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.PaperArc65
abbrev RecordIdx := Fin 20 × Fin 10
def readRecord (r : RecordIdx → ℂ) : Moves := fun i j => r (i,j)
def scalarRecords : Set (RecordIdx → ℂ) :=
  {r | ∃ v : Moves, SlotGood v ∧
    (∀ i, evalPsi (readRecord r) (markedPoint i)=0) ∧
    ∀ j, evalPsi (readRecord r) (movedPoint j (v j))=0}
theorem evalPsi_complement (s : Moves) (v : SlotC) :
    evalPsi s (seedFrame (0,v))=v := by
  rw [evalPsi_apply,LinearEquiv.symm_apply_apply,map_zero,add_zero]
theorem evalPsi_surjective (s : Moves) : Function.Surjective (evalPsi s) :=
  fun v => ⟨seedFrame (0,v),evalPsi_complement s v⟩
theorem scalar_arcs : PaperDominance57.ArcDirections scalarRecords (0 : RecordIdx → ℂ) := by
  intro u
  let w : Moves := movingPartial.symm (fun j k => -u (j,k))
  let C := curveCore w
  let Q := curveSlot w
  let G := normalGuard w
  have hC : evalM 0 C=1 := curveCore_origin w
  have hQ : evalM 0 Q=(fun (j : Fin 20) (k : Fin 10) => -u (j,k)) :=
    (curveSlot_origin w).trans (movingPartial.apply_symm_apply _)
  have hG : G.eval 0=1 := normalGuard_origin w
  refine ⟨fun k => guardedNumer C Q G k.1 k.2,guardedDen C G,
    guarded_origin_den C G hC hG,?_,?_⟩
  · intro k
    rw [guarded_origin_num C Q G hC hG,hQ]
    exact neg_neg _
  · intro t ht
    obtain ⟨hd,hg⟩ := guarded_factors C G ht
    let r : RecordIdx → ℂ :=
      fun k => (t/(guardedDen C G).eval t)*(guardedNumer C Q G k.1 k.2).eval t+0
    have hr : readRecord r=curveRecord w t := by
      funext j k
      change (t/(guardedDen C G).eval t)*(guardedNumer C Q G j k).eval t+0=_
      rw [add_zero]
      exact guarded_arc_eq C Q G ht j k
    change ∃ v, SlotGood v ∧
      (∀ i, evalPsi (readRecord r) (markedPoint i)=0) ∧
      ∀ j, evalPsi (readRecord r) (movedPoint j (v j))=0
    rw [hr]
    exact ⟨t • w,normalGuard_good w hg,curveRecord_solves w hd⟩
theorem scalar_records_dominate (p : MvPolynomial RecordIdx ℂ) (hp : p≠0) :
    ∃ r ∈ scalarRecords, MvPolynomial.eval r p≠0 :=
  PaperDominance57.separates scalar_arcs p hp
#print axioms evalPsi_surjective
#print axioms scalar_arcs
#print axioms scalar_records_dominate
end RectangularH3.Paper.SmallSeam
