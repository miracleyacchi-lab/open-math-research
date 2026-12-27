import U2AtOneRegularPhysicalRawLTheEntireActualRankRosterSendsEveryOriginalSmallOwnerPolarByTheSameLinearReadIntoItsTruePostcutCoefficientPlaneWithZeroReadOnlyForZeroFormDec27
import U2AnyActualUnrestrictedRawFieldPeriodConstrainsTheSumOfTheTrueMarkedNativePolarDimensionsWithNoGenericityAssumptionDec26R4
namespace RectangularH3.Gale
open Nodal RawArbitraryFieldDimensionDec26 Module LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- Relabel the actual global rank by a BIJECTION, not a padded embedding.
Input is precisely the common read on the bare source Ann from §6.108.
On the real axes its output now applies to the named original double polar
of the actual r mark list used by the official Grid. No injectivity of a
global coefficient read is assumed; only its individual original zero test. -/
theorem u2_the_entire_marked_physical_ranking_and_the_fixed_first_axis_relabelling_put_each_actual_original_nodal_double_polar_into_the_same_unchanged_complex_receiver_or_sender_plane_dec27
 {A S I V:Type}[Fintype A][AddCommGroup V][Module ℂ V]{a b r:ℕ}
 (axes:A≃Fin a)(marks:S≃Fin r)(px:S→A→ℂ)(py:S→Fin b→ℂ)
 (owner:I→S)(read:(Fin b→A→ℂ)→ₗ[ℂ]V)(W:I→Submodule ℂ V)
 (resources:∀i,∀F:Fin b→A→ℂ,Nodal.Ann px py (owner i) F→read F∈W i ∧ (read F=0→F=0)):
 ∃(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)(read':Bank ℂ a b→ₗ[ℂ]V),
 (∀s j,x (marks s) (axes j)=px s j) ∧ (∀s,y (marks s)=py s) ∧
 ∀i,∀F∈both x y (marks (owner i)),read' F∈W i ∧ (read' F=0→F=0):=by
 classical
 let x:=fun (k:Fin r)(j:Fin a)=>px (marks.symm k) (axes.symm j)
 let y:=fun k:Fin r=>py (marks.symm k)
 let get:(Bank ℂ a b)→ₗ[ℂ](Fin b→A→ℂ):=LinearMap.pi (fun j=>LinearMap.pi (fun i=>(LinearMap.proj (axes i)).comp (LinearMap.proj j)))
 have inj:Function.Injective get:=by
  intro F H eq;funext j i
  obtain ⟨a,rfl⟩:=axes.surjective i
  exact congrFun (congrFun eq j) a
 have hx(s j):x (marks s) (axes j)=px s j:=by simp [x]
 have hy(s):y (marks s)=py s:=by simp [y]
 refine ⟨x,y,read.comp get,hx,hy,?_⟩
 intro i F hF
 have l(s:S)(j:Fin b):leftAt (x (marks s)) j F=∑a,px s a*get F j a:=by
  rw[left_apply,←axes.sum_comp (fun a=>x (marks s) a*F j a)]
  simp only [hx]
  rfl
 have old:Nodal.Ann px py (owner i) (get F):=by
  refine ⟨?_,?_,?_⟩
  · intro s
    have atS:=congrFun (LinearMap.mem_ker.mp hF.1) (marks s)
    change (∑j,y (marks s) j*leftAt (x (marks s)) j F)=0 at atS
    simpa only [hy,l] using atS
  · intro a
    have atA:=congrFun (LinearMap.mem_ker.mp hF.2.2) (axes a)
    change (∑j,y (marks (owner i)) j*F j (axes a))=0 at atA
    simpa only [hy] using atA
  · intro j
    have atJ:=congrFun (LinearMap.mem_ker.mp hF.2.1) j
    change leftAt (x (marks (owner i))) j F=0 at atJ
    exact (l _ j).symm.trans atJ
 obtain ⟨yes,zero⟩:=resources i _ old
 exact ⟨yes,fun z=>inj ((zero z).trans (map_zero get).symm)⟩
end
end RectangularH3.Gale
