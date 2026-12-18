import SplitGenericThirdRuns168
import SplitReceiver2UnitTable169
import SplitFullThirdSegments163

namespace RectangularH3.SmallWide.Split169
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split165 RectangularH3.SmallWide.Split168
noncomputable section

/-- Receiver 2 only: 27 unit seats in exact completion-first receipt order. -/
def r2CompactSections : Fin 27 → List ThirdRun
  | 0 => [⟨118,12,true⟩,⟨0,14,false⟩,⟨568,1,false⟩]
  | 1 => [⟨130,12,true⟩,⟨1,14,false⟩,⟨569,1,false⟩]
  | 2 => [⟨142,12,true⟩,⟨2,14,false⟩,⟨570,1,false⟩]
  | 3 => [⟨154,12,true⟩,⟨3,14,false⟩,⟨571,1,false⟩]
  | 4 => [⟨166,12,true⟩,⟨4,14,false⟩,⟨572,1,false⟩]
  | 5 => [⟨178,13,true⟩,⟨5,14,false⟩]
  | 6 => [⟨191,13,true⟩,⟨6,14,false⟩]
  | 7 => [⟨204,13,true⟩,⟨7,14,false⟩]
  | 8 => [⟨217,13,true⟩,⟨8,14,false⟩]
  | 9 => [⟨230,13,true⟩,⟨9,14,false⟩]
  | 10 => [⟨243,13,true⟩,⟨10,14,false⟩]
  | 11 => [⟨256,13,true⟩,⟨11,14,false⟩]
  | 12 => [⟨347,6,true⟩,⟨12,13,false⟩,⟨566,8,false⟩]
  | 13 => [⟨385,10,true⟩,⟨18,13,false⟩,⟨576,4,false⟩]
  | 14 => [⟨395,13,true⟩,⟨19,13,false⟩,⟨553,1,false⟩]
  | 15 => [⟨408,13,true⟩,⟨20,13,false⟩,⟨554,1,false⟩]
  | 16 => [⟨421,13,true⟩,⟨21,13,false⟩,⟨555,1,false⟩]
  | 17 => [⟨434,13,true⟩,⟨22,13,false⟩,⟨556,1,false⟩]
  | 18 => [⟨447,13,true⟩,⟨23,13,false⟩,⟨557,1,false⟩]
  | 19 => [⟨460,13,true⟩,⟨24,13,false⟩,⟨558,1,false⟩]
  | 20 => [⟨473,13,true⟩,⟨25,13,false⟩,⟨567,1,false⟩]
  | 21 => [⟨496,11,true⟩,⟨38,8,false⟩,⟨564,8,false⟩]
  | 22 => [⟨507,12,true⟩,⟨32,7,false⟩,⟨559,8,false⟩]
  | 23 => [⟨519,12,true⟩,⟨33,7,false⟩,⟨560,8,false⟩]
  | 24 => [⟨531,12,true⟩,⟨34,7,false⟩,⟨561,8,false⟩]
  | 25 => [⟨543,10,true⟩,⟨579,2,true⟩,⟨35,7,false⟩,⟨562,8,false⟩]
  | 26 => [⟨581,12,true⟩,⟨36,7,false⟩,⟨563,8,false⟩]
  | _ => []

def r2CompactThird : ThirdSeatRuns (2:Fin 15) 27 27 := ⟨r2UnitSlots,r2CompactSections⟩

set_option maxHeartbeats 1000000 in
theorem r2_third_check (s : Fin 27) : r2CompactThird.check s=true := by
  fin_cases s <;> decide +kernel

def unit2Third (s j : Fin 27) : Fin 593 :=
  r2CompactThird.mark r2_third_check s j

set_option maxHeartbeats 1000000 in
theorem r2_third_labels_receipt (s : Fin 27) :
    r2CompactThird.labels s=r2ThirdReceipt s := by
  fin_cases s <;> decide +kernel

theorem r2_third_mark_receipt (s j : Fin 27) :
    (unit2Third s j).val=(r2ThirdReceipt s)[j.val]! := by
  let h : j.val<(r2CompactThird.labels s).length :=
    (r2CompactThird.length_of_check s (r2_third_check s)).symm ▸ j.isLt
  have he := r2_third_labels_receipt s
  have h' : j.val<(r2ThirdReceipt s).length := he ▸ h
  change (r2CompactThird.labels s)[j.val]'h=(r2ThirdReceipt s)[j.val]!
  exact (List.getElem_of_eq he h).trans (getElem!_pos (r2ThirdReceipt s) j.val h').symm

theorem r2_unit_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 2,vecMul (z t.val) G=axis (thirdAssigned 2 t.val))
    (s j : Fin 27) : vecMul (z (unit2Third s j)) G=axis (r2UnitSlots s) :=
  r2CompactThird.factor_of_full r2_third_check z G hfull s j

/-- Exact literal third factor on the shared raw polynomial variable
family; not a separately chosen quotient for these 27 seats. -/
def r2UnitThirdRow (s j : Fin 27) (l : Fin 118) : MvPolynomial (RawVar 593 118) ℂ :=
  rawPoly (unit2Third s j) l

theorem r2_full_third_with_units (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead 2)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 2,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 2 t.val)) ∧
      ∀ (s j : Fin 27),
        vecMul (fun l => eval p (r2UnitThirdRow s j l)) G=axis (r2UnitSlots s) := by
  obtain ⟨p,hp,hfull⟩ := full_segmented_third 2 E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
  refine ⟨p,hp,hfull,fun s j => ?_⟩
  simp only [r2UnitThirdRow,rawPoly,eval_X]
  exact r2_unit_third_of_full z G hfull s j

#print axioms r2_third_mark_receipt
#print axioms r2_unit_third_of_full
#print axioms r2_full_third_with_units
end
end RectangularH3.SmallWide.Split169
