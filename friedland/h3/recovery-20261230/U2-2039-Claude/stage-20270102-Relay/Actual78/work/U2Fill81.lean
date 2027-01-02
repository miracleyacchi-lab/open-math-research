import U2Dense81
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


def FullWith (w:ℕ) :=
  ∃ (R:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K)
    (s:C (site (instanceTable a b t) z i.val).P)
    (Z:AtPoint (instanceTable a b t) a z i.val → C (site (instanceTable a b t) z i.val).l)
    (A:Fin w → C (site (instanceTable a b t) z i.val).K),
    Inside D (Pic E (D.rebase u Y) i) R ∧
    finrank ℂ (Repeat.V (site (instanceTable a b t) z i.val).K (site (instanceTable a b t) z i.val).l) ≤
      extended h (Repeat.Fill.Shared.adapt (replaceY (imageData D W i h hp R s)
         (imageY D u Y E i R)) Z) A Finset.univ

theorem extend_group {w:ℕ} (adr:Addresses u E i hp) (fl:D.Flexible)
    (full:∀j:Fin a,j≠killedGroup i→(U j).map (Pic E (D.rebase u Y) i)=⊤)
    (I:Index (instanceTable a b t) a z i.val)
    (g:Fin a) (gi:g≠i) (gj:g≠prev59 i) (gk:g≠killedGroup i)
    (lo:w≤allowance (instanceTable a b t) z g.val)
    (count:w≤(collect u E i I g).card)
    (hit:FullWith D u Y E W i h hp w) : TryOne D u Y E W i h hp I := by
  obtain ⟨R,s,Z,A,ok,rank⟩:=hit
  obtain ⟨J,sub,card⟩:=Finset.exists_subset_card_eq count
  have room:(basicPart (p (instanceTable a b t) z g.val) J).card≤allowance (instanceTable a b t) z g.val:=
    (Finset.card_filter_le _ _).trans (card.le.trans lo)
  let e:↥J ≃ Fin w:=Fintype.equivFinOfCardEq (by simp [card])
  obtain ⟨F,leg,_,ev⟩:=select_cols (full _ gk) (ok g) J (free_axes D fl g J room) (fun y=>A (e y))
  let H:Trial (instanceTable a b t) a (site (instanceTable a b t) z i.val).K:=Function.update R g F
  have atg:H g=F:=Function.update_self _ _ _
  have ne (j:Fin a) (r:j≠g):H j=R j:=Function.update_of_ne r _ _
  have nice:Inside D (Pic E (D.rebase u Y) i) H:=by
    intro j
    by_cases x:j=g
    · subst j;rw [atg];exact leg
    rw [ne j x];exact ok j
  refine ⟨H,s,Z,nice,?_⟩
  unfold testOne
  rw [fixed_core D u Y E W i h hp R H adr (ne i (Ne.symm gi)) (ne _ (Ne.symm gj)) s]
  refine rank.trans ((dominate _ _ _ _ _ _ ?_).trans (Nat.le_add_right _ _))
  intro k _
  let r:=e.symm k
  obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp (sub r.property)).2
  refine ⟨j,hj,?_⟩
  rw [tail_image,eq,shift_eq]
  change A k=H g (Pi.single r.val 1)
  rw [atg,ev r,show e r=k from e.apply_symm_apply k]

#print axioms extend_group

end Flex81
end
end RectangularH3.U2Jan.High77

