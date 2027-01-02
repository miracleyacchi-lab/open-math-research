import U2Quota81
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

variable {σ:Type} {U:Fin a → Submodule ℂ (C b)}
    (D:Assembly (instanceTable a b t) a b z U) (u:Idx (instanceTable a b t) a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ)
    (Z:Matrix (Fin n) (Fin c) ℂ) (E:Nets (instanceTable a b t) a b c n z) (W:D.Bases)
    (i:Fin a) (h:(site (instanceTable a b t) z i.val).Ok) (hp:(site (instanceTable a b t) z i.val).P≤((instanceTable a b t)).M i.val)



variable (L:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)


variable (H:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)

theorem fixed_core (adr:Addresses u E i hp)
    (own:H i=L i) (back:H (prev59 i)=L (prev59 i))
    (s:C (site (instanceTable a b t) z i.val).P) :
    replaceY (imageData D W i h hp H s) (imageY D u Y E i H)=
      replaceY (imageData D W i h hp L s) (imageY D u Y E i L) := by
  have eq:imageData D W i h hp H s=imageData D W i h hp L s:=by
    unfold imageData;rw [back]
  rw [eq]
  have same (j:AtPoint (instanceTable a b t) a z i.val)
      (g:Fin a) (r:Fin ((instanceTable a b t).M g.val))
      (p:(E i).pair.right.keep j=u ⟨g,r⟩) (e:H g=L g) :
      imageY D u Y E i H j=imageY D u Y E i L j:=by
    unfold imageY
    rw [p,shift_eq,shift_eq]
    exact congrArg (fun f:C ((instanceTable a b t).M g.val) →ₗ[ℂ] C ((instanceTable a b t).K i.val)=>f (Pi.single r 1)) e
  let A:=imageData D W i h hp L s
  have h1:(fun j=>imageY D u Y E i H (.inl j))=(fun j=>imageY D u Y E i L (.inl j)):=by
    exact funext fun j=>same _ i _ (adr.1 j) own
  have h2:rightAt A (imageY D u Y E i H)=rightAt A (imageY D u Y E i L):=by
    funext l
    rcases l with j|⟨j,k⟩
    · obtain ⟨r,e,_⟩:=adr.2.1 j
      exact same _ _ r e back
    obtain ⟨r,e,_⟩:=adr.2.2 j
    simp only [rightAt,Sum.elim_inr,same _ _ r e back]
  unfold replaceY
  rw [h1,h2]

theorem tail_image (j:Last (instanceTable a b t) a z i.val) :
    Sum.elim (spare (imageY D u Y E i L)) (rest (imageY D u Y E i L)) j=
      imageAt u Y (Pic E (D.rebase u Y) i) L (labelAt E i j) := by
  cases j <;> rfl

#print axioms fixed_core
#print axioms tail_image

end Flex81
end
end RectangularH3.U2Jan.High77

