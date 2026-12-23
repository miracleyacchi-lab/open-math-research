import EvenDivisorActualMarkedKernel1520
import EvenDivisorActualTail1442
namespace RectangularH3.EvenDivisor
open Matrix Module RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Original §6.156 low quotient branch: k≤2, enough available
ordinary points to span the residual third factor. The already
accepted tail proof consumes these actual ordinary tests with no
marked conditions (the initial prefix has length zero).
This supplies the residual kernel condition only, not GridSpan
until the original conormal identification is supplied. -/
theorem generic_small_quotient_zero1520 {k B l N:ℕ}
    (hk:0<k) (hk2:k≤2) (hb:k<B) (hN:l≤N) :
    Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 N l B→ℂ=>
        prefixSolution1442 (⊤:Submodule ℂ (Form1442 l k))
          (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
          (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
          (normalRawZ1442 p) (normalRawY1442 p) N=⊥)) := by
  have hN' : l+(k-1)/2≤0+N:=by omega
  have hTail:=generic_even_actual_tail1442 (m:=0) (N:=N) (l:=l) hk hb hN'
  apply hTail.mono
  intro z hz
  obtain ⟨p0,hp0⟩:=hz.nonempty
  have hdim : Module.finrank ℂ (⊤:Submodule ℂ (Form1442 l k))≤2*N := by
    rw [finrank_top]
    have he:Module.finrank ℂ (Form1442 l k)=k*l:=by
      simpa [Module.finrank_pi,Fintype.card_prod] using (formCoordinateEquiv1520 l k).finrank_eq
    rw [he]
    have hh:=Nat.mul_le_mul hk2 hN
    omega
  exact hp0 ⊤ hdim (by intro F i;exact Fin.elim0 i)

#print axioms generic_small_quotient_zero1520
end
end RectangularH3.EvenDivisor
