import U2Final80
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


variable {U:Fin a → Submodule ℂ (C b)}
  (D:Assembly T a b z U) (Q:C b →ₗ[ℂ] C k) (L:Trial T a k)


theorem shift (ok:Inside D Q L) (j:Fin a) (r:Fin (T.M j.val))
    (far:p T z j.val≤r.val) (full:(U j).map Q=⊤) (y:C k) :
    ∃ L':Trial T a k,Inside D Q L' ∧
      (∀ g,∀ v:C (T.M g.val),Supp (p T z g.val) v → L' g v=L g v) ∧
      L' j (Pi.single r 1)=y ∧
      ∀ g:Idx T a,g≠⟨j,r⟩ → L' g.1 (Pi.single g.2 1)=L g.1 (Pi.single g.2 1) := by
  let f:=L j+(LinearMap.proj r).smulRight (y-L j (Pi.single r 1))
  have eq (v:C (T.M j.val)):f v=L j v+v r • (y-L j (Pi.single r 1)):=rfl
  have same (v:C (T.M j.val)) (h:Supp (p T z j.val) v) : f v=L j v:=by
    rw [eq,h r far,zero_smul,add_zero]
  let L':Trial T a k:=Function.update L j f
  have atj:L' j=f:=Function.update_self _ _ _
  have other (g:Fin a) (ne:g≠j):L' g=L g:=Function.update_of_ne ne _ _
  have hw (v) (hv:v∈(D.f j).W) : Supp (p T z j.val) v:=by
    rw [←(D.sites j).1];exact (D.f j).support _ hv
  refine ⟨L',?_,?_,?_,?_⟩
  · intro g
    by_cases h:g=j
    · subst g
      rw [atj]
      refine ⟨by rw [full];exact fun _=>Submodule.mem_top,?_,?_,?_⟩
      · intro v hv
        rw [same v (hw _ hv)]
        exact (ok j).2.1 _ hv
      · intro v hv
        have small:Supp (p T z j.val) v:=by
          obtain ⟨w,e,rfl⟩:=hv
          intro d hd
          simp [diagonal,hw w ((D.sizes j).1 e) d hd]
        rw [same v small]
        exact (ok j).2.2.1 _ hv
      intro v hv
      rw [same v (hw _ hv.1)]
      exact (ok j).2.2.2 _ hv
    rw [other g h]
    exact ok g
  · intro g v hv
    by_cases h:g=j
    · subst g;rw [atj];exact same v hv
    rw [other g h]
  · rw [atj,eq,Pi.single_eq_same,one_smul];abel
  rintro ⟨g,s⟩ h
  change L' g (Pi.single s 1)=L g (Pi.single s 1)
  by_cases hg:g=j
  · subst g
    have e:r≠s:=by rintro rfl;exact h rfl
    rw [atj,eq,Pi.single_eq_of_ne e,zero_smul,add_zero]
  rw [other g hg]

#print axioms shift

end Flex81
end
end RectangularH3.U2Jan.High77

