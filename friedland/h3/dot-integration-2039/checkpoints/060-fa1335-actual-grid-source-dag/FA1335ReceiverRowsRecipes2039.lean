import FAV24PhysicalRecipe2039
import FA1335ReceiverRowsData2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d K ell prev Owner Label ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def EData : Array (Array Nat) := #[#[0,3,4,5,6,1,2],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,3,4,5,6,7,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,1,2,4,5,7,6,3],#[0,3,4,5,6,1,2],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,1,2,3,6,4,5],#[0,1,2,3,6,4,5],#[0,1,2,4,6,3,5],#[0,1,2,4,6,3,5],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,1,2,5,6,3,4],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[2,3,4,6,7,5,0,1],#[2,3,4,6,7,5,0,1],#[2,3,4,6,7,5,0,1],#[1,2,3,4,7,5,6,0],#[1,2,3,4,7,5,6,0],#[1,2,3,4,7,5,6,0],#[0,3,4,5,6,7,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,1,2,4,5,7,6,3],#[0,3,4,5,6,1,2],#[0,3,4,5,6,1,2],#[1,3,4,5,6,0,2],#[1,3,4,5,6,0,2],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[2,3,4,5,6,0,1],#[0,1,2,3,4,5,6],#[0,1,2,3,4,5,6],#[0,1,2,3,5,4,6],#[0,1,2,3,5,4,6],#[0,1,2,3,6,4,5],#[0,1,2,3,6,4,5],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[2,3,4,6,7,5,0,1],#[2,3,4,6,7,5,0,1],#[2,3,4,6,7,5,0,1],#[1,2,3,4,7,5,6,0],#[1,2,3,4,7,5,6,0],#[1,2,3,4,7,5,6,0],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[0,4,5,6,7,1,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[1,4,5,6,7,0,2,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[2,4,5,6,7,0,1,3],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[3,4,5,6,7,0,1,2],#[0,3,4,5,6,7,1,2],#[0,3,4,5,6,7,1,2],#[1,3,4,5,6,7,0,2],#[1,3,4,5,6,7,0,2],#[2,3,4,5,6,7,0,1],#[2,3,4,5,6,7,0,1],#[0,1,2,3,6,7,4,5],#[0,1,2,3,6,7,4,5],#[0,1,2,4,6,7,3,5],#[0,1,2,4,6,7,3,5],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,5,6,7,3,4],#[0,1,2,4,5,7,6,3],#[0,1,2,4,5,7,6,3]]
def Eraw (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (v : Fin (ks g i) ⊕ Fin (dk g i)) : ℕ :=
  if h : rowTransferNat g i j w=0 then (finSumFinEquiv v).val
  else (EData[(transferIdx g i j w h).val]!)[(finSumFinEquiv v).val]!

theorem Ebound : ∀g i j w v,Eraw g i j w v<m g i.succ := by decide +kernel
def Efn (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (v : Fin (ks g i) ⊕ Fin (dk g i)) : Fin (m g i.succ) :=
  ⟨Eraw g i j w v,Ebound g i j w v⟩
theorem EinjAll : ∀g i j w x y,Efn g i j w x=Efn g i j w y→x=y := by decide +kernel
theorem EsurjAll : ∀g i j w (v:Fin (m g i.succ)),∃x,Efn g i j w x=v := by decide +kernel
noncomputable def rowEquiv (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) :
    Fin (ks g i) ⊕ Fin (dk g i) ≃ Fin (m g i.succ) :=
  Equiv.ofBijective (Efn g i j w) ⟨fun x y h=>EinjAll g i j w x y h,EsurjAll g i j w⟩

def selNat (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) : ℕ :=
  if h:rowTransferNat g i j w=0 then 0 else sel (transferIdx g i j w h)
theorem selBound : ∀g i j w,selNat g i j w<dk g i := by decide +kernel
def rowSel (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) : Fin (dk g i) :=
  ⟨selNat g i j w,selBound g i j w⟩
def rowKind (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) : Bool :=
  if h:rowTransferNat g i j w=0 then false else kind (transferIdx g i j w h)

def rowMask (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (v : Fin (m g i.succ)) : Bool :=
  if h:rowTransferNat g i j w=0 then decide (v=rowPivot g i j w)
  else inSourceMask (transferIdx g i j w h)
    (ownerLabel ⟨reverseTag g i.succ,v⟩)

theorem transferPivotExact : ∀g i j w,rowTransferNat g i j w≠0→
    Efn g i j w (.inr (rowSel g i j w))=rowPivot g i j w := by decide +kernel
noncomputable def rows (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) :
    SlotRecipe2039 (m g i.succ) (ks g i) (dk g i) :=
  if rowTransferNat g i j w=0 then .single (rowPivot g i j w)
  else transferRecipe2039 (rowEquiv g i j w) (rowSel g i j w)
    (rowKind g i j w) (rowMask g i j w)

theorem rowPivotExact (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) :
    (rows g i j w).pivot=rowPivot g i j w := by
  classical
  unfold rows
  by_cases h:rowTransferNat g i j w=0
  · simp [h,SlotRecipe2039.pivot]
  · rw [if_neg h]
    unfold transferRecipe2039
    split <;> exact transferPivotExact g i j w h

theorem rowPivotsUnique : ∀g i j x y,rowPivot g i j x=rowPivot g i j y→x=y := by decide +kernel
theorem rowPivotInj (g : Owner) (i : Fin 11) (j : Fin (ell g)) :
    Function.Injective (fun w=>(rows g i j w).pivot) := by
  intro x y h
  exact rowPivotsUnique g i j x y (by simpa only [rowPivotExact] using h)

theorem actualMaskPivot : ∀g i j w,rowKind g i j w=true→
    rowMask g i j w (Efn g i j w (.inr (rowSel g i j w)))=true := by decide +kernel
theorem actualMaskComp : ∀g i j w v,rowKind g i j w=true→
    rowMask g i j w (rowPivot g i j v)=true→
    ∃x:Fin (dk g i),rowPivot g i j v=Efn g i j w (.inr x) := by decide +kernel
theorem rowCompatible (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w v : Fin (n g i j)) :
    (rows g i j w).compatible (rows g i j v).pivot := by
  classical
  rw [rowPivotExact g i j v]
  unfold rows
  by_cases h:rowTransferNat g i j w=0
  · rw [if_pos h]
    trivial
  · rw [if_neg h]
    unfold transferRecipe2039
    by_cases ht:rowKind g i j w=true
    · rw [if_pos ht]
      exact ⟨actualMaskPivot g i j w ht,actualMaskComp g i j w v ht⟩
    · rw [if_neg ht]
      trivial

#print axioms Efn
#print axioms EinjAll
#print axioms EsurjAll
#print axioms rowPivotInj
#print axioms rowCompatible
end RectangularH3.FAActual13352039
