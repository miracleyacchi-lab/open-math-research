import U2Tags78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 2300000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Global78
variable {m k l:ℕ} {I:Type} 

open Assembly
variable {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly T a b z U) (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets T a b c n z) (W:D.Bases) (v:Fin n → ℂ)

abbrev AtPoint (T:Table) (a z i:ℕ) := Points (site T z i) (Spare T a z i) (flexible T a z i)
abbrev Ordinary (T:Table) (a z:ℕ) := Σ i:Fin a,AtPoint T a z i.val
abbrev Change (T:Table) (a:ℕ) := Σ i:Fin a,Fin (T.M i.val) × Fin (T.d i.val)
abbrev Keys (T:Table) (a z:ℕ) := Ordinary T a z ⊕ Change T a
def fixedRow {J:Type} (w:J → ℂ) : Row54 Unit J :=
  ⟨1,1,fun _=>0,0,0,0,0,0,w,false,fun _ _=>rfl⟩

theorem fixed_valid {J:Type} (w:J → ℂ) : (fixedRow w).Valid 0 := by
  refine ⟨fun _=>RatioAt.const _,fun _ _ h=>False.elim (h rfl),?_⟩
  intro _ _
  simp [Row54.partB,fixedRow,eval54]

@[simp] theorem fixed_initial {J:Type} (w:J → ℂ) : (fixedRow w).initial 0=w := by
  simp [fixedRow,Row54.initial,Row54.partA,eval54]

@[simp] theorem fixed_actual {J:Type} (w:J → ℂ) (τ:Unit → ℂ) (η:ℂ) :
    (fixedRow w).actual τ η=w := by
  simp [fixedRow,Row54.actual,Row54.partA,eval54]

def ordinary (j:Fin a) (x:AtPoint T a z j.val) :=
  includeAt T z j (tensor (Pic E Y j (Y ((E j).pair.right.keep x))) ((E j).pair.right.projection Z (Z ((E j).pair.right.keep x))))

def toReceiver (j:Fin a) (p:Fin n) : C b →ₗ[ℂ] Out T a z :=
  let w:=(E j).pair.right.projection Z (Z p)
  ((includeAt T z j).comp (slice w)).comp (Pic E Y j)

def fast (T:Table) (z:ℕ) (j:Fin a) (x:Fin (T.M j.val)) (l:Fin (T.d j.val)) : Bool :=
  decide (p T z j.val≤x.val ∧
    ¬(CentralPlan.e T z j.val=1 ∧ x.val=p T z j.val ∧ l.val<T.d j.val-CentralPlan.r T z j.val))

def changeRow (j:Fin a) (x:Fin (T.M j.val)) (l:Fin (T.d j.val)) : Row54 Unit (Place T a z) :=
  ⟨_,(D.S j).p,(D.S j).vary,readGroup u v j,(W j l).val,x,
    (toReceiver Y Z E j (u ⟨j,x⟩)).comp (D.f j).φ,
    (toReceiver Y Z E (next59 j) (u ⟨j,x⟩)).comp (D.f j).φ,
    0,fast T z j x l,(D.f j).support _ (W j l).property⟩

def rows : Keys T a z → Row54 Unit (Place T a z) :=
  Sum.elim (fun q=>fixedRow (ordinary Y Z E q.1 q.2))
    (fun q=>changeRow D u Y Z E W v q.1 q.2.1 q.2.2)

def firstSpan :=
  span ℂ (Set.range (fun k=>(rows D u Y Z E W v k).initial 0))

theorem ordinary_mem (j:Fin a) (x:AtPoint T a z j.val) :
    ordinary Y Z E j x∈firstSpan D u Y Z E W v :=
  Submodule.subset_span ⟨.inl ⟨j,x⟩,fixed_initial _⟩

#print axioms fixed_valid
#print axioms ordinary_mem
end Global78
end
end RectangularH3.U2Jan.High77
