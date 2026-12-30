import FAR5ActualMarkDataV22039
import FAR5ActualRREFReadV22039

open Matrix
namespace FACombo.R5
noncomputable section
namespace ActualMarkData2039
variable {a b r n0 W0 out p E : ℕ} [Fact (Nat.Prime p)]
variable (D:ActualMarkData2039 (a:=a) (b:=b) (r:=r) (n0:=n0) (W0:=W0) (out:=out))

/-- The single actual radial RREF product supplies the true selected
pivot inverse. No repeated matrix product or independently chosen
radial basis. -/
def radialChartFromRREF (sel:Fin n0≃Fin n0) (split:Fin n0⊕Fin E≃Fin W0)
    (C:Matrix (Fin n0) (Fin n0) (ZMod p))
    (R:Matrix (Fin n0) (Fin W0) (ZMod p))
    (prod:C*D.selectedRadial sel=R)
    (pivot:∀i j,R i (split (.inl j))=if i=j then 1 else 0) :
    RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E)
      (castX (p:=p) D.X) (castY (p:=p) D.Y) :=
  D.radialChart sel split C (pivotInverse_of_actualRREF (D.selectedRadial sel) split C R prod pivot)

/-- The exact same RREF product also proves that the common restricted
chart is the supplied literal free-coordinate table. Only true pivot
and free row identities are needed; the original exterior coordinates
are built into ActualMarkData, not assumed to vanish independently. -/
theorem radialChartFromRREF_W (sel:Fin n0≃Fin n0) (split:Fin n0⊕Fin E≃Fin W0)
    (C:Matrix (Fin n0) (Fin n0) (ZMod p))
    (R:Matrix (Fin n0) (Fin W0) (ZMod p))
    (B:Matrix (Fin W0) (Fin E) (ZMod p))
    (prod:C*D.selectedRadial sel=R)
    (pivot:∀i j,R i (split (.inl j))=if i=j then 1 else 0)
    (kernelPivot:∀i j,B (split (.inl i)) j= -R i (split (.inr j)))
    (kernelFree:∀i j,B (split (.inr i)) j=if i=j then 1 else 0) :
    (D.radialChartFromRREF sel split C R prod pivot).W=B := by
  change kernelChart ((radialRows (castX (p:=p) D.X) (castY (p:=p) D.Y)).submatrix
      (fun t=>D.active (sel t)) (fun u=>D.cells (.inl u))) split C=B
  rw [D.selectedRadial_eq]
  exact kernelChart_eq_table (D.selectedRadial sel) split C R B prod kernelPivot kernelFree

#print axioms radialChartFromRREF
#print axioms radialChartFromRREF_W
end ActualMarkData2039
end
end FACombo.R5
