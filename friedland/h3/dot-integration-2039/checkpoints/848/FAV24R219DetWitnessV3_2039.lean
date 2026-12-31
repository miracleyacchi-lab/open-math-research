import FAV24IncidenceDetWitnessCoordV3_2039
import FAV24R219IncidenceReceiverArithmeticV3_2039
open RectangularH3
open scoped BigOperators
namespace RectangularH3.FA2039S.R219Incidence2039
private theorem m_lt_22 : ∀i:Fin 13,m i<22 := by decide +kernel
private theorem pivot_partition (i:Fin 13) :
 Fintype.card (Σg:IncDFull plan i,Fin (22-plan.M g.val-1))=plan.f i := by
 classical
 change Fintype.card (Σg:{g:Fin 13//g∈full i},Fin (22-m g.val-1))=f i
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 change (∑g:(full i), (K g.val-1))=f i
 have hs : (∑g:(full i), (K g.val-1))=∑g∈full i,(K g-1) :=
   Finset.sum_coe_sort (full i) (fun g:Fin 13=>K g-1)
 rw [hs]
 have hb:=incomingBudget i
 unfold f
 omega

theorem detWitness : ∀i j,∃Y:Fin 219→Fin 22→ℂ,(incLocalA plan Y i j).det≠0 :=
 incDetWitness_coord plan (fun i=>(sourceDims i).2.1) m_lt_22 pivot_partition
#print axioms detWitness
end RectangularH3.FA2039S.R219Incidence2039
