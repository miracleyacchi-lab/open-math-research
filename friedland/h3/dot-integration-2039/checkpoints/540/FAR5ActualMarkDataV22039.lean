import FAR5OriginalSystematicReadMin2039

open Matrix
namespace FACombo.R5
noncomputable section
variable {a b r n0 W0 out p E : ℕ}

/-- One exact original M.2 mark list: actual vectors on active marks and
one actual coordinate product for each excluded cell. The two period
tests use the same physical marks and literal coordinate restriction. -/
structure ActualMarkData2039 where
  labels : Fin n0⊕Fin out≃Fin r
  cells : Fin W0⊕Fin out≃Cell a b
  activeX : FACombo.ZRows n0 a
  activeY : FACombo.ZRows n0 b

namespace ActualMarkData2039
variable (D : ActualMarkData2039 (a:=a) (b:=b) (r:=r) (n0:=n0) (W0:=W0) (out:=out))

def X : FACombo.ZRows r a := fun t i =>
  Sum.elim (fun u=>D.activeX u i) (fun u=>if i=(D.cells (.inr u)).2 then 1 else 0) (D.labels.symm t)

def Y : FACombo.ZRows r b := fun t j =>
  Sum.elim (fun u=>D.activeY u j) (fun u=>if j=(D.cells (.inr u)).1 then 1 else 0) (D.labels.symm t)

def active : Fin n0↪Fin r :=
  ⟨fun t=>D.labels (.inl t),fun _ _ h=>Sum.inl_injective (D.labels.injective h)⟩
def outside : Fin out↪Fin r :=
  ⟨fun t=>D.labels (.inr t),fun _ _ h=>Sum.inr_injective (D.labels.injective h)⟩

theorem activeX_read (t:Fin n0) (i:Fin a) : D.X (D.active t) i=D.activeX t i := by
  change Sum.elim _ _ (D.labels.symm (D.labels (.inl t)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem activeY_read (t:Fin n0) (j:Fin b) : D.Y (D.active t) j=D.activeY t j := by
  change Sum.elim _ _ (D.labels.symm (D.labels (.inl t)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem outsideX_read (t:Fin out) (i:Fin a) :
    D.X (D.outside t) i=(if i=(D.cells (.inr t)).2 then 1 else 0) := by
  change Sum.elim _ _ (D.labels.symm (D.labels (.inr t)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem outsideY_read (t:Fin out) (j:Fin b) :
    D.Y (D.outside t) j=(if j=(D.cells (.inr t)).1 then 1 else 0) := by
  change Sum.elim _ _ (D.labels.symm (D.labels (.inr t)))=_
  rw [Equiv.symm_apply_apply]
  rfl

variable [Fact (Nat.Prime p)]
/-- Literal active radix products in the supplied original selected-row
order. The common selected row permutation is only read as indices;
no row rank or unused equation is assumed. -/
def selectedRadial (sel:Fin n0≃Fin n0) : Matrix (Fin n0) (Fin W0) (ZMod p) :=
  fun t u=>(D.activeX (sel t) (D.cells (.inl u)).2:ZMod p)*
    (D.activeY (sel t) (D.cells (.inl u)).1:ZMod p)

theorem selectedRadial_eq (sel:Fin n0≃Fin n0) :
    (radialRows (castX (p:=p) D.X) (castY (p:=p) D.Y)).submatrix
      (fun t=>D.active (sel t)) (fun u=>D.cells (.inl u))=D.selectedRadial (p:=p) sel := by
  ext t u
  change (D.X (D.active (sel t)) (D.cells (.inl u)).2:ZMod p)*
    (D.Y (D.active (sel t)) (D.cells (.inl u)).1:ZMod p)=
      (D.activeX (sel t) (D.cells (.inl u)).2:ZMod p)*
      (D.activeY (sel t) (D.cells (.inl u)).1:ZMod p)
  rw [D.activeX_read,D.activeY_read]

/-- The entire restricted common radial chart from its one actual
selected pivot inverse, with exact exterior marks already built in. -/
def radialChart (sel:Fin n0≃Fin n0) (split:Fin n0⊕Fin E≃Fin W0)
    (C:Matrix (Fin n0) (Fin n0) (ZMod p))
    (check:C*pivotBlock (D.selectedRadial (p:=p) sel) split=1) :
      RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E)
        (castX (p:=p) D.X) (castY (p:=p) D.Y) where
  cellSplit:=D.cells
  activeMark:=sel.toEmbedding.trans D.active
  coordinateMark:=D.outside
  coordinateX:=by
    intro t i
    change (D.X (D.outside t) i:ZMod p)=_
    rw [D.outsideX_read]
    split <;> simp
  coordinateY:=by
    intro t j
    change (D.Y (D.outside t) j:ZMod p)=_
    rw [D.outsideY_read]
    split <;> simp
  pivotFree:=split
  inverse:=C
  inverseEq:=by
    change C*pivotBlock ((radialRows (castX (p:=p) D.X) (castY (p:=p) D.Y)).submatrix
      (fun t=>D.active (sel t)) (fun u=>D.cells (.inl u))) split=1
    rw [D.selectedRadial_eq]
    exact check

/-- Literal original indexing: designated old dedicated marks are first
k, and shared marks are the following q, although Compress.systematic
takes Sum.inl for shared and Sum.inr for dedicated. -/
def ownerMarks {q k:ℕ} (fit:k+q≤n0) : (Fin q⊕Fin k)↪Fin r :=
  ⟨fun z=>D.active (Sum.elim
      (fun j=>⟨k+j.val,by have h:=j.isLt;omega⟩)
      (fun i=>⟨i.val,by have h:=i.isLt;omega⟩) z),
    by
      intro x y h
      have he:=D.active.injective h
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          apply congrArg Sum.inl
          apply Fin.ext
          exact Nat.add_left_cancel (congrArg Fin.val he)
        | inr j =>
          have he':k+i.val=j.val:=congrArg Fin.val he
          have hj:=j.isLt
          omega
      | inr i =>
        cases y with
        | inr j =>
          apply congrArg Sum.inr
          exact Fin.ext (congrArg (fun z:Fin n0=>z.val) he)
        | inl j =>
          have he':i.val=k+j.val:=congrArg Fin.val he
          have hi:=i.isLt
          omega⟩

#print axioms activeX_read
#print axioms selectedRadial_eq
#print axioms radialChart
#print axioms ownerMarks
end ActualMarkData2039
end
end FACombo.R5
